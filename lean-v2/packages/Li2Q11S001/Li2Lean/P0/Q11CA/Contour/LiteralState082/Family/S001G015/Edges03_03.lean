/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G015.Coordinates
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
def q11EdgeS001G015082P03U : Rat := ((2224992017889620153079 : Rat) / 1252267778780159761250)
def q11EdgeS001G015082P03LogArgument : Rat := ((4965455053048818522281516207450303393180241 : Rat) / 1568174589770995146019745258073657001562500)
def q11EdgeS001G015082P03AtanArgument : Rat := ((741664005963206717693 : Rat) / 40641485887500000000)
theorem q11EdgeS001G015082P03U_exact : q11EdgeS001G015082X - pinnedEdge 3 = q11EdgeS001G015082P03U := by
  have hBridge1 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5009071115120639045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252267778780159761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030637518508880015441 : Int) * 32 - (20 : Int) * 5009071115120639045000) * (1252267778780159761250 : Int) = (2224992017889620153079 : Int) * 5009071115120639045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G015082X - pinnedEdge 3) = N3.frac (2224992017889620153079) (1252267778780159761250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082P03U = N3.frac (2224992017889620153079) (1252267778780159761250) := rfl
  have hInt9 : (1252267778780159761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252267778780159761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2224992017889620153079 : Int) * 1252267778780159761250 = (2224992017889620153079 : Int) * 1252267778780159761250 := rfl
  have hBridge12 : (q11EdgeS001G015082X - pinnedEdge 3) = q11EdgeS001G015082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G015082P03LogArgument_exact : q11EdgeS001G015082P03U ^ 2 + q11EdgeS001G015082Y ^ 2 = q11EdgeS001G015082P03LogArgument := by
  have hBridge1 : q11EdgeS001G015082P03U = N3.frac (2224992017889620153079) (1252267778780159761250) := rfl
  have hInt2 : (1252267778780159761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252267778780159761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568174589770995146019745258073657001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224992017889620153079 : Int) * (2224992017889620153079 : Int) * (1568174589770995146019745258073657001562500 : Int) = (4950589479672523767317609957450303393180241 : Int) * 1252267778780159761250 * 1252267778780159761250 := rfl
  have hBridge6 : (q11EdgeS001G015082P03U * q11EdgeS001G015082P03U) = N3.frac (4950589479672523767317609957450303393180241) (1568174589770995146019745258073657001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03U ^ 2) = (q11EdgeS001G015082P03U * q11EdgeS001G015082P03U) := pow_two q11EdgeS001G015082P03U
  have hBridge8 : (q11EdgeS001G015082P03U ^ 2) = N3.frac (4950589479672523767317609957450303393180241) (1568174589770995146019745258073657001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt10 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97539566130000000 : Int) * (97539566130000000 : Int) * (1003631737453436893452636965167140481 : Int) = (9513966960828643176900000000000000 : Int) * 1001814223024127809 * 1001814223024127809 := rfl
  have hBridge14 : (q11EdgeS001G015082Y * q11EdgeS001G015082Y) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G015082Y ^ 2) = (q11EdgeS001G015082Y * q11EdgeS001G015082Y) := pow_two q11EdgeS001G015082Y
  have hBridge16 : (q11EdgeS001G015082Y ^ 2) = N3.frac (9513966960828643176900000000000000) (1003631737453436893452636965167140481) := hBridge15.trans hBridge14
  have hInt17 : (1568174589770995146019745258073657001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003631737453436893452636965167140481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1568174589770995146019745258073657001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4950589479672523767317609957450303393180241 : Int) * 1003631737453436893452636965167140481 + (9513966960828643176900000000000000 : Int) * 1568174589770995146019745258073657001562500) * (1568174589770995146019745258073657001562500 : Int) = (4965455053048818522281516207450303393180241 : Int) * 1568174589770995146019745258073657001562500 * 1003631737453436893452636965167140481 := rfl
  have hBridge21 : ((q11EdgeS001G015082P03U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = N3.frac (4965455053048818522281516207450303393180241) (1568174589770995146019745258073657001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G015082P03LogArgument = N3.frac (4965455053048818522281516207450303393180241) (1568174589770995146019745258073657001562500) := rfl
  have hInt23 : (1568174589770995146019745258073657001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568174589770995146019745258073657001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4965455053048818522281516207450303393180241 : Int) * 1568174589770995146019745258073657001562500 = (4965455053048818522281516207450303393180241 : Int) * 1568174589770995146019745258073657001562500 := rfl
  have hBridge26 : ((q11EdgeS001G015082P03U ^ 2) + (q11EdgeS001G015082Y ^ 2)) = q11EdgeS001G015082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G015082P03AtanArgument_exact : q11EdgeS001G015082P03U / q11EdgeS001G015082Y = q11EdgeS001G015082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G015082P03U = N3.frac (2224992017889620153079) (1252267778780159761250) := rfl
  have hBridge2 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
  have hInt3 : (1252267778780159761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40641485887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (97539566130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2224992017889620153079 : Int) * 1001814223024127809 * (40641485887500000000 : Int) = (741664005963206717693 : Int) * 1252267778780159761250 * (97539566130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G015082P03U / q11EdgeS001G015082Y) = N3.frac (741664005963206717693) (40641485887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G015082P03AtanArgument = N3.frac (741664005963206717693) (40641485887500000000) := rfl
  have hInt10 : (40641485887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40641485887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (741664005963206717693 : Int) * 40641485887500000000 = (741664005963206717693 : Int) * 40641485887500000000 := rfl
  have hBridge13 : (q11EdgeS001G015082P03U / q11EdgeS001G015082Y) = q11EdgeS001G015082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G015082P03LogK : Int := 2
def q11EdgeS001G015082P03LogDown : Rat := ((870371131447 : Rat) / 1099511627776)
def q11EdgeS001G015082P03LogUp : Rat := ((108796391431 : Rat) / 137438953472)
def q11EdgeS001G015082P03LogY : Rat := ((-229140496329 : Rat) / 1969882759223)
theorem q11EdgeS001G015082P03LogK_exact : logRed q11EdgeS001G015082P03LogArgument = q11EdgeS001G015082P03LogK := by
  have hBridge1 : q11EdgeS001G015082P03LogArgument = N3.frac (4965455053048818522281516207450303393180241) (1568174589770995146019745258073657001562500) := rfl
  have hInt2 : (1568174589770995146019745258073657001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-80193464750295212232727566099076950686639 : Int) * 4965455053048818522281516207450303393180241 + (253923923626383642857395183096418705550616 : Int) * 1568174589770995146019745258073657001562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G015082P03LogArgument.num = (4965455053048818522281516207450303393180241 : Int) ∧ q11EdgeS001G015082P03LogArgument.den = (1568174589770995146019745258073657001562500 : Nat) := N3.canonical hInt2 (-80193464750295212232727566099076950686639) (253923923626383642857395183096418705550616) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4965455053048818522281516207450303393180241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4965455053048818522281516207450303393180241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4965455053048818522281516207450303393180241 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568174589770995146019745258073657001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568174589770995146019745258073657001562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568174589770995146019745258073657001562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1568174589770995146019745258073657001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3136349179541990292039490516147314003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4965455053048818522281516207450303393180241 : Int) * 1 * (3136349179541990292039490516147314003125000 : Int) = (4965455053048818522281516207450303393180241 : Int) * 1568174589770995146019745258073657001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G015082P03LogArgument / pow2z (1 : Int)) = N3.frac (4965455053048818522281516207450303393180241) (3136349179541990292039490516147314003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3136349179541990292039490516147314003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3136349179541990292039490516147314003124999 rfl
  have hInt41 : (4 : Int) * 3136349179541990292039490516147314003125000 < (4965455053048818522281516207450303393180241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2350968440978494398686586557761654167040722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G015082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G015082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G015082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4965455053048818522281516207450303393180241 : Int) - (Nat.log2 1568174589770995146019745258073657001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G015082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G015082P03LogDown_exact : rdn (q11EdgeS001G015082P03LogArgument / pow2z q11EdgeS001G015082P03LogK) = q11EdgeS001G015082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G015082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P03LogArgument = N3.frac (4965455053048818522281516207450303393180241) (1568174589770995146019745258073657001562500) := rfl
  have hInt10 : (1568174589770995146019745258073657001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4965455053048818522281516207450303393180241 : Int) * 1 * (6272698359083980584078981032294628006250000 : Int) = (4965455053048818522281516207450303393180241 : Int) * 1568174589770995146019745258073657001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P03LogArgument / pow2z q11EdgeS001G015082P03LogK) = N3.frac (4965455053048818522281516207450303393180241) (6272698359083980584078981032294628006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6272698359083980584078981032294628006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870371131447 : Int) * 6272698359083980584078981032294628006250000 ≤ (4965455053048818522281516207450303393180241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4606413569966175081881758000876631726224016 rfl
  have hInt18 : (4965455053048818522281516207450303393180241 : Int) * 1099511627776 < ((870371131447 : Int)+1) * 6272698359083980584078981032294628006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1666284789117805502197223031417996280025983 rfl
  have hBridge19 : (rdn (q11EdgeS001G015082P03LogArgument / pow2z q11EdgeS001G015082P03LogK)) = N3.frac (870371131447) 1099511627776 := root129_rdn_cert (870371131447 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P03LogDown = N3.frac (870371131447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870371131447 : Int) * 1099511627776 = (870371131447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G015082P03LogArgument / pow2z q11EdgeS001G015082P03LogK)) = q11EdgeS001G015082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P03LogUp_exact : rup (q11EdgeS001G015082P03LogArgument / pow2z q11EdgeS001G015082P03LogK) = q11EdgeS001G015082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G015082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G015082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G015082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P03LogArgument = N3.frac (4965455053048818522281516207450303393180241) (1568174589770995146019745258073657001562500) := rfl
  have hInt10 : (1568174589770995146019745258073657001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6272698359083980584078981032294628006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4965455053048818522281516207450303393180241 : Int) * 1 * (6272698359083980584078981032294628006250000 : Int) = (4965455053048818522281516207450303393180241 : Int) * 1568174589770995146019745258073657001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P03LogArgument / pow2z q11EdgeS001G015082P03LogK) = N3.frac (4965455053048818522281516207450303393180241) (6272698359083980584078981032294628006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6272698359083980584078981032294628006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870371131448 : Int)-1) * 6272698359083980584078981032294628006250000 < (4965455053048818522281516207450303393180241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4606413569966175081881758000876631726224015 rfl
  have hInt18 : (4965455053048818522281516207450303393180241 : Int) * 1099511627776 ≤ (870371131448 : Int) * 6272698359083980584078981032294628006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1666284789117805502197223031417996280025984 rfl
  have hBridge19 : (rup (q11EdgeS001G015082P03LogArgument / pow2z q11EdgeS001G015082P03LogK)) = N3.frac (870371131448) 1099511627776 := root129_rup_cert (870371131448 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G015082P03LogUp = N3.frac (108796391431) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870371131448 : Int) * 137438953472 = (108796391431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G015082P03LogArgument / pow2z q11EdgeS001G015082P03LogK)) = q11EdgeS001G015082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G015082P03LogY_exact : logCoordinate q11EdgeS001G015082P03LogDown = q11EdgeS001G015082P03LogY := by
  have hBridge1 : q11EdgeS001G015082P03LogDown = N3.frac (870371131447) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((870371131447 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-229140496329 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G015082P03LogDown - (1 : Rat)) = N3.frac (-229140496329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((870371131447 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1969882759223 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G015082P03LogDown + (1 : Rat)) = N3.frac (1969882759223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-229140496329 : Int) * 1099511627776 * (1969882759223 : Int) = (-229140496329 : Int) * 1099511627776 * (1969882759223 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G015082P03LogDown - (1 : Rat)) / (q11EdgeS001G015082P03LogDown + (1 : Rat))) = N3.frac (-229140496329) (1969882759223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G015082P03LogDown = ((q11EdgeS001G015082P03LogDown - (1 : Rat)) / (q11EdgeS001G015082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G015082P03LogDown = N3.frac (-229140496329) (1969882759223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt23 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-229140496329 : Int) * 1969882759223 = (-229140496329 : Int) * 1969882759223 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G015082P03LogDown = q11EdgeS001G015082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G015082P03LogH0 : Rat := ((340278793334112720707696173023696449818391647115554388194914321104615926736422543912059098052394196107617457001882772979719628 : Rat) / 338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865)
def q11EdgeS001G015082P03LogH1 : Rat := ((88009488095304085975285938846188594209070530456888106747106058131212845745814125954720609978878991329 : Rat) / 261881619354149046028867079183532003600096451946072347120946478894888672283775444108179644354582975555)
def q11EdgeS001G015082P03LogH2 : Rat := ((4543122715215362312527806164499398226495115780748706494188350266175456415328 : Rat) / 22495880929938760453859023232156081014422050477024904860090974856204598753265)
def q11EdgeS001G015082P03LogH3 : Rat := ((167398236371333411450928284090869635129128766384535 : Rat) / 1159450579377131150583502548351550369946608265678957)
def q11EdgeS001G015082P03LogH4 : Rat := ((43157367239445321869487188 : Rat) / 384163370423317959364809171)
def q11EdgeS001G015082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P03LogP1 : Rat := ((52505367057900462476241 : Rat) / 3880438085084019791563729)
def q11EdgeS001G015082P03LogP2 : Rat := ((2756813569884859066921988525856592073489490081 : Rat) / 15057799732170534423162370757812342466839068385441)
def q11EdgeS001G015082P03LogP3 : Rat := ((144747508397005453709126846035096576683647011688813420505025667665521 : Rat) / 58430859558282494685348112291314496141355975264999752883353181444687269489)
def q11EdgeS001G015082P03LogP4 : Rat := ((7600021059101300726469409633401572921141767534376457036240131797931665025633056365397386561 : Rat) / 226737332774155018206811323968425977142940651035560473697789159216353828817121596630458566540764481)
def q11EdgeS001G015082P03LogP5 : Rat := ((399041895355887218971779213146062050517530380302717390121994676839204562529098688789045771727234778987707955197201 : Rat) / 879840181407200259782979432635132615683774373221001009751766348558842864774133901055979353955013770629465286931302091109649)
def q11EdgeS001G015082P03LogP6 : Rat := ((20951841187141164331224265913749479020688043004969832784719727868732996283284285609609956412237145335650873735454797184645263297932201441 : Rat) / 3414165348719732769934993702515671743459488028600781159300193480260752764713154733154135923949726606778032988229792982734922760371556663582510321121)
theorem q11EdgeS001G015082P03LogH6_exact : hsum (q11EdgeS001G015082P03LogY ^ 2) 6 0 = q11EdgeS001G015082P03LogH6 := by
  have hBridge1 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt2 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge6 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge8 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G015082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G015082P03LogH5_exact : hsum (q11EdgeS001G015082P03LogY ^ 2) 5 1 = q11EdgeS001G015082P03LogH5 := by
  have hBridge1 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt2 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge6 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge8 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52505367057900462476241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3880438085084019791563729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH6)) = q11EdgeS001G015082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P03LogY ^ 2) 5 0 q11EdgeS001G015082P03LogH6 q11EdgeS001G015082P03LogH5 q11EdgeS001G015082P03LogH6_exact hBridge32
theorem q11EdgeS001G015082P03LogH4_exact : hsum (q11EdgeS001G015082P03LogY ^ 2) 4 2 = q11EdgeS001G015082P03LogH4 := by
  have hBridge1 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt2 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge6 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge8 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P03LogH4 = N3.frac (43157367239445321869487188) (384163370423317959364809171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42684818935924217707201019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52505367057900462476241 : Int) * (1 : Int) * (42684818935924217707201019 : Int) = (52505367057900462476241 : Int) * 3880438085084019791563729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH5) = N3.frac (52505367057900462476241) (42684818935924217707201019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42684818935924217707201019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384163370423317959364809171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42684818935924217707201019 + (52505367057900462476241 : Int) * 9) * (384163370423317959364809171 : Int) = (43157367239445321869487188 : Int) * 9 * 42684818935924217707201019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH5)) = N3.frac (43157367239445321869487188) (384163370423317959364809171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384163370423317959364809171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384163370423317959364809171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43157367239445321869487188 : Int) * 384163370423317959364809171 = (43157367239445321869487188 : Int) * 384163370423317959364809171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH5)) = q11EdgeS001G015082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P03LogY ^ 2) 4 1 q11EdgeS001G015082P03LogH5 q11EdgeS001G015082P03LogH4 q11EdgeS001G015082P03LogH5_exact hBridge32
theorem q11EdgeS001G015082P03LogH3_exact : hsum (q11EdgeS001G015082P03LogY ^ 2) 3 3 = q11EdgeS001G015082P03LogH3 := by
  have hBridge1 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt2 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge6 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge8 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P03LogH3 = N3.frac (167398236371333411450928284090869635129128766384535) (1159450579377131150583502548351550369946608265678957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P03LogH4 = N3.frac (43157367239445321869487188) (384163370423317959364809171) := rfl
  have hInt19 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384163370423317959364809171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165635797053875878654786078335935767135229752239851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52505367057900462476241 : Int) * (43157367239445321869487188 : Int) * (165635797053875878654786078335935767135229752239851 : Int) = (251777045351076113734600822133409713414144877812 : Int) * 3880438085084019791563729 * 384163370423317959364809171 := rfl
  have hBridge23 : ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH4) = N3.frac (251777045351076113734600822133409713414144877812) (165635797053875878654786078335935767135229752239851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165635797053875878654786078335935767135229752239851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1159450579377131150583502548351550369946608265678957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165635797053875878654786078335935767135229752239851 + (251777045351076113734600822133409713414144877812 : Int) * 7) * (1159450579377131150583502548351550369946608265678957 : Int) = (167398236371333411450928284090869635129128766384535 : Int) * 7 * 165635797053875878654786078335935767135229752239851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH4)) = N3.frac (167398236371333411450928284090869635129128766384535) (1159450579377131150583502548351550369946608265678957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1159450579377131150583502548351550369946608265678957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1159450579377131150583502548351550369946608265678957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167398236371333411450928284090869635129128766384535 : Int) * 1159450579377131150583502548351550369946608265678957 = (167398236371333411450928284090869635129128766384535 : Int) * 1159450579377131150583502548351550369946608265678957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH4)) = q11EdgeS001G015082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P03LogY ^ 2) 3 2 q11EdgeS001G015082P03LogH4 q11EdgeS001G015082P03LogH3 q11EdgeS001G015082P03LogH4_exact hBridge32
theorem q11EdgeS001G015082P03LogH2_exact : hsum (q11EdgeS001G015082P03LogY ^ 2) 2 4 = q11EdgeS001G015082P03LogH2 := by
  have hBridge1 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt2 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge6 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge8 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P03LogH2 = N3.frac (4543122715215362312527806164499398226495115780748706494188350266175456415328) (22495880929938760453859023232156081014422050477024904860090974856204598753265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P03LogH3 = N3.frac (167398236371333411450928284090869635129128766384535) (1159450579377131150583502548351550369946608265678957) := rfl
  have hInt19 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1159450579377131150583502548351550369946608265678957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4499176185987752090771804646431216202884410095404980972018194971240919750653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52505367057900462476241 : Int) * (167398236371333411450928284090869635129128766384535 : Int) * (4499176185987752090771804646431216202884410095404980972018194971240919750653 : Int) = (8789305845522044351200303613636404722141137068745104434031058986907332935 : Int) * 3880438085084019791563729 * 1159450579377131150583502548351550369946608265678957 := rfl
  have hBridge23 : ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH3) = N3.frac (8789305845522044351200303613636404722141137068745104434031058986907332935) (4499176185987752090771804646431216202884410095404980972018194971240919750653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4499176185987752090771804646431216202884410095404980972018194971240919750653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22495880929938760453859023232156081014422050477024904860090974856204598753265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4499176185987752090771804646431216202884410095404980972018194971240919750653 + (8789305845522044351200303613636404722141137068745104434031058986907332935 : Int) * 5) * (22495880929938760453859023232156081014422050477024904860090974856204598753265 : Int) = (4543122715215362312527806164499398226495115780748706494188350266175456415328 : Int) * 5 * 4499176185987752090771804646431216202884410095404980972018194971240919750653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH3)) = N3.frac (4543122715215362312527806164499398226495115780748706494188350266175456415328) (22495880929938760453859023232156081014422050477024904860090974856204598753265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22495880929938760453859023232156081014422050477024904860090974856204598753265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22495880929938760453859023232156081014422050477024904860090974856204598753265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4543122715215362312527806164499398226495115780748706494188350266175456415328 : Int) * 22495880929938760453859023232156081014422050477024904860090974856204598753265 = (4543122715215362312527806164499398226495115780748706494188350266175456415328 : Int) * 22495880929938760453859023232156081014422050477024904860090974856204598753265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH3)) = q11EdgeS001G015082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P03LogY ^ 2) 2 3 q11EdgeS001G015082P03LogH3 q11EdgeS001G015082P03LogH2 q11EdgeS001G015082P03LogH3_exact hBridge32
theorem q11EdgeS001G015082P03LogH1_exact : hsum (q11EdgeS001G015082P03LogY ^ 2) 1 5 = q11EdgeS001G015082P03LogH1 := by
  have hBridge1 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt2 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge6 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge8 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P03LogH1 = N3.frac (88009488095304085975285938846188594209070530456888106747106058131212845745814125954720609978878991329) (261881619354149046028867079183532003600096451946072347120946478894888672283775444108179644354582975555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P03LogH2 = N3.frac (4543122715215362312527806164499398226495115780748706494188350266175456415328) (22495880929938760453859023232156081014422050477024904860090974856204598753265) := rfl
  have hInt19 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22495880929938760453859023232156081014422050477024904860090974856204598753265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87293873118049682009622359727844001200032150648690782373648826298296224094591814702726548118194325185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52505367057900462476241 : Int) * (4543122715215362312527806164499398226495115780748706494188350266175456415328 : Int) * (87293873118049682009622359727844001200032150648690782373648826298296224094591814702726548118194325185 : Int) = (238538325751467988554526372781531003012793269399108124485743944305540550407437083998020620228222048 : Int) * 3880438085084019791563729 * 22495880929938760453859023232156081014422050477024904860090974856204598753265 := rfl
  have hBridge23 : ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH2) = N3.frac (238538325751467988554526372781531003012793269399108124485743944305540550407437083998020620228222048) (87293873118049682009622359727844001200032150648690782373648826298296224094591814702726548118194325185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87293873118049682009622359727844001200032150648690782373648826298296224094591814702726548118194325185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261881619354149046028867079183532003600096451946072347120946478894888672283775444108179644354582975555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87293873118049682009622359727844001200032150648690782373648826298296224094591814702726548118194325185 + (238538325751467988554526372781531003012793269399108124485743944305540550407437083998020620228222048 : Int) * 3) * (261881619354149046028867079183532003600096451946072347120946478894888672283775444108179644354582975555 : Int) = (88009488095304085975285938846188594209070530456888106747106058131212845745814125954720609978878991329 : Int) * 3 * 87293873118049682009622359727844001200032150648690782373648826298296224094591814702726548118194325185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH2)) = N3.frac (88009488095304085975285938846188594209070530456888106747106058131212845745814125954720609978878991329) (261881619354149046028867079183532003600096451946072347120946478894888672283775444108179644354582975555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261881619354149046028867079183532003600096451946072347120946478894888672283775444108179644354582975555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261881619354149046028867079183532003600096451946072347120946478894888672283775444108179644354582975555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88009488095304085975285938846188594209070530456888106747106058131212845745814125954720609978878991329 : Int) * 261881619354149046028867079183532003600096451946072347120946478894888672283775444108179644354582975555 = (88009488095304085975285938846188594209070530456888106747106058131212845745814125954720609978878991329 : Int) * 261881619354149046028867079183532003600096451946072347120946478894888672283775444108179644354582975555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH2)) = q11EdgeS001G015082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P03LogY ^ 2) 1 4 q11EdgeS001G015082P03LogH2 q11EdgeS001G015082P03LogH1 q11EdgeS001G015082P03LogH2_exact hBridge32
theorem q11EdgeS001G015082P03LogH0_exact : hsum (q11EdgeS001G015082P03LogY ^ 2) 0 6 = q11EdgeS001G015082P03LogH0 := by
  have hBridge1 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt2 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge6 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge8 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G015082P03LogH0 = N3.frac (340278793334112720707696173023696449818391647115554388194914321104615926736422543912059098052394196107617457001882772979719628) (338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G015082P03LogH1 = N3.frac (88009488095304085975285938846188594209070530456888106747106058131212845745814125954720609978878991329) (261881619354149046028867079183532003600096451946072347120946478894888672283775444108179644354582975555) := rfl
  have hInt19 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (261881619354149046028867079183532003600096451946072347120946478894888672283775444108179644354582975555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52505367057900462476241 : Int) * (88009488095304085975285938846188594209070530456888106747106058131212845745814125954720609978878991329 : Int) * (338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 : Int) = (1540323492340620691249091459170392780138513425468999440484276909461423798380992005507046779713894415273321533331467902504763 : Int) * 3880438085084019791563729 * 261881619354149046028867079183532003600096451946072347120946478894888672283775444108179644354582975555 := rfl
  have hBridge23 : ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH1) = N3.frac (1540323492340620691249091459170392780138513425468999440484276909461423798380992005507046779713894415273321533331467902504763) (338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 + (1540323492340620691249091459170392780138513425468999440484276909461423798380992005507046779713894415273321533331467902504763 : Int) * 1) * (338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 : Int) = (340278793334112720707696173023696449818391647115554388194914321104615926736422543912059098052394196107617457001882772979719628 : Int) * 1 * 338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH1)) = N3.frac (340278793334112720707696173023696449818391647115554388194914321104615926736422543912059098052394196107617457001882772979719628) (338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (340278793334112720707696173023696449818391647115554388194914321104615926736422543912059098052394196107617457001882772979719628 : Int) * 338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 = (340278793334112720707696173023696449818391647115554388194914321104615926736422543912059098052394196107617457001882772979719628 : Int) * 338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G015082P03LogY ^ 2) * q11EdgeS001G015082P03LogH1)) = q11EdgeS001G015082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G015082P03LogY ^ 2) 0 5 q11EdgeS001G015082P03LogH1 q11EdgeS001G015082P03LogH0 q11EdgeS001G015082P03LogH1_exact hBridge32
theorem q11EdgeS001G015082P03LogP0_exact : (q11EdgeS001G015082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P03LogP0 := by
  have hBridge1 : q11EdgeS001G015082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G015082P03LogP1_exact : (q11EdgeS001G015082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P03LogP1 := by
  have hBridge1 : q11EdgeS001G015082P03LogP1 = N3.frac (52505367057900462476241) (3880438085084019791563729) := rfl
  have hBridge2 : q11EdgeS001G015082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt4 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge8 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge10 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52505367057900462476241 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1 * 3880438085084019791563729 := rfl
  have hBridge15 : (q11EdgeS001G015082P03LogP0 * (q11EdgeS001G015082P03LogY ^ 2)) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52505367057900462476241 : Int) * 3880438085084019791563729 = (52505367057900462476241 : Int) * 3880438085084019791563729 := rfl
  have hBridge19 : (q11EdgeS001G015082P03LogP0 * (q11EdgeS001G015082P03LogY ^ 2)) = q11EdgeS001G015082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P03LogY ^ 2) 0 q11EdgeS001G015082P03LogP0 q11EdgeS001G015082P03LogP1 q11EdgeS001G015082P03LogP0_exact hBridge19
theorem q11EdgeS001G015082P03LogP2_exact : (q11EdgeS001G015082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P03LogP2 := by
  have hBridge1 : q11EdgeS001G015082P03LogP2 = N3.frac (2756813569884859066921988525856592073489490081) (15057799732170534423162370757812342466839068385441) := rfl
  have hBridge2 : q11EdgeS001G015082P03LogP1 = N3.frac (52505367057900462476241) (3880438085084019791563729) := rfl
  have hBridge3 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt4 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge8 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge10 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge9.trans hBridge8
  have hInt11 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15057799732170534423162370757812342466839068385441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52505367057900462476241 : Int) * (52505367057900462476241 : Int) * (15057799732170534423162370757812342466839068385441 : Int) = (2756813569884859066921988525856592073489490081 : Int) * 3880438085084019791563729 * 3880438085084019791563729 := rfl
  have hBridge15 : (q11EdgeS001G015082P03LogP1 * (q11EdgeS001G015082P03LogY ^ 2)) = N3.frac (2756813569884859066921988525856592073489490081) (15057799732170534423162370757812342466839068385441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15057799732170534423162370757812342466839068385441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15057799732170534423162370757812342466839068385441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2756813569884859066921988525856592073489490081 : Int) * 15057799732170534423162370757812342466839068385441 = (2756813569884859066921988525856592073489490081 : Int) * 15057799732170534423162370757812342466839068385441 := rfl
  have hBridge19 : (q11EdgeS001G015082P03LogP1 * (q11EdgeS001G015082P03LogY ^ 2)) = q11EdgeS001G015082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P03LogY ^ 2) 1 q11EdgeS001G015082P03LogP1 q11EdgeS001G015082P03LogP2 q11EdgeS001G015082P03LogP1_exact hBridge19
theorem q11EdgeS001G015082P03LogP3_exact : (q11EdgeS001G015082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P03LogP3 := by
  have hBridge1 : q11EdgeS001G015082P03LogP3 = N3.frac (144747508397005453709126846035096576683647011688813420505025667665521) (58430859558282494685348112291314496141355975264999752883353181444687269489) := rfl
  have hBridge2 : q11EdgeS001G015082P03LogP2 = N3.frac (2756813569884859066921988525856592073489490081) (15057799732170534423162370757812342466839068385441) := rfl
  have hBridge3 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt4 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge8 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge10 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge9.trans hBridge8
  have hInt11 : (15057799732170534423162370757812342466839068385441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58430859558282494685348112291314496141355975264999752883353181444687269489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2756813569884859066921988525856592073489490081 : Int) * (52505367057900462476241 : Int) * (58430859558282494685348112291314496141355975264999752883353181444687269489 : Int) = (144747508397005453709126846035096576683647011688813420505025667665521 : Int) * 15057799732170534423162370757812342466839068385441 * 3880438085084019791563729 := rfl
  have hBridge15 : (q11EdgeS001G015082P03LogP2 * (q11EdgeS001G015082P03LogY ^ 2)) = N3.frac (144747508397005453709126846035096576683647011688813420505025667665521) (58430859558282494685348112291314496141355975264999752883353181444687269489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58430859558282494685348112291314496141355975264999752883353181444687269489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58430859558282494685348112291314496141355975264999752883353181444687269489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144747508397005453709126846035096576683647011688813420505025667665521 : Int) * 58430859558282494685348112291314496141355975264999752883353181444687269489 = (144747508397005453709126846035096576683647011688813420505025667665521 : Int) * 58430859558282494685348112291314496141355975264999752883353181444687269489 := rfl
  have hBridge19 : (q11EdgeS001G015082P03LogP2 * (q11EdgeS001G015082P03LogY ^ 2)) = q11EdgeS001G015082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P03LogY ^ 2) 2 q11EdgeS001G015082P03LogP2 q11EdgeS001G015082P03LogP3 q11EdgeS001G015082P03LogP2_exact hBridge19
theorem q11EdgeS001G015082P03LogP4_exact : (q11EdgeS001G015082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P03LogP4 := by
  have hBridge1 : q11EdgeS001G015082P03LogP4 = N3.frac (7600021059101300726469409633401572921141767534376457036240131797931665025633056365397386561) (226737332774155018206811323968425977142940651035560473697789159216353828817121596630458566540764481) := rfl
  have hBridge2 : q11EdgeS001G015082P03LogP3 = N3.frac (144747508397005453709126846035096576683647011688813420505025667665521) (58430859558282494685348112291314496141355975264999752883353181444687269489) := rfl
  have hBridge3 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt4 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge8 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge10 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge9.trans hBridge8
  have hInt11 : (58430859558282494685348112291314496141355975264999752883353181444687269489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226737332774155018206811323968425977142940651035560473697789159216353828817121596630458566540764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144747508397005453709126846035096576683647011688813420505025667665521 : Int) * (52505367057900462476241 : Int) * (226737332774155018206811323968425977142940651035560473697789159216353828817121596630458566540764481 : Int) = (7600021059101300726469409633401572921141767534376457036240131797931665025633056365397386561 : Int) * 58430859558282494685348112291314496141355975264999752883353181444687269489 * 3880438085084019791563729 := rfl
  have hBridge15 : (q11EdgeS001G015082P03LogP3 * (q11EdgeS001G015082P03LogY ^ 2)) = N3.frac (7600021059101300726469409633401572921141767534376457036240131797931665025633056365397386561) (226737332774155018206811323968425977142940651035560473697789159216353828817121596630458566540764481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226737332774155018206811323968425977142940651035560473697789159216353828817121596630458566540764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (226737332774155018206811323968425977142940651035560473697789159216353828817121596630458566540764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7600021059101300726469409633401572921141767534376457036240131797931665025633056365397386561 : Int) * 226737332774155018206811323968425977142940651035560473697789159216353828817121596630458566540764481 = (7600021059101300726469409633401572921141767534376457036240131797931665025633056365397386561 : Int) * 226737332774155018206811323968425977142940651035560473697789159216353828817121596630458566540764481 := rfl
  have hBridge19 : (q11EdgeS001G015082P03LogP3 * (q11EdgeS001G015082P03LogY ^ 2)) = q11EdgeS001G015082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P03LogY ^ 2) 3 q11EdgeS001G015082P03LogP3 q11EdgeS001G015082P03LogP4 q11EdgeS001G015082P03LogP3_exact hBridge19
theorem q11EdgeS001G015082P03LogP5_exact : (q11EdgeS001G015082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P03LogP5 := by
  have hBridge1 : q11EdgeS001G015082P03LogP5 = N3.frac (399041895355887218971779213146062050517530380302717390121994676839204562529098688789045771727234778987707955197201) (879840181407200259782979432635132615683774373221001009751766348558842864774133901055979353955013770629465286931302091109649) := rfl
  have hBridge2 : q11EdgeS001G015082P03LogP4 = N3.frac (7600021059101300726469409633401572921141767534376457036240131797931665025633056365397386561) (226737332774155018206811323968425977142940651035560473697789159216353828817121596630458566540764481) := rfl
  have hBridge3 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt4 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge8 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge10 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge9.trans hBridge8
  have hInt11 : (226737332774155018206811323968425977142940651035560473697789159216353828817121596630458566540764481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (879840181407200259782979432635132615683774373221001009751766348558842864774133901055979353955013770629465286931302091109649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7600021059101300726469409633401572921141767534376457036240131797931665025633056365397386561 : Int) * (52505367057900462476241 : Int) * (879840181407200259782979432635132615683774373221001009751766348558842864774133901055979353955013770629465286931302091109649 : Int) = (399041895355887218971779213146062050517530380302717390121994676839204562529098688789045771727234778987707955197201 : Int) * 226737332774155018206811323968425977142940651035560473697789159216353828817121596630458566540764481 * 3880438085084019791563729 := rfl
  have hBridge15 : (q11EdgeS001G015082P03LogP4 * (q11EdgeS001G015082P03LogY ^ 2)) = N3.frac (399041895355887218971779213146062050517530380302717390121994676839204562529098688789045771727234778987707955197201) (879840181407200259782979432635132615683774373221001009751766348558842864774133901055979353955013770629465286931302091109649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (879840181407200259782979432635132615683774373221001009751766348558842864774133901055979353955013770629465286931302091109649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (879840181407200259782979432635132615683774373221001009751766348558842864774133901055979353955013770629465286931302091109649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (399041895355887218971779213146062050517530380302717390121994676839204562529098688789045771727234778987707955197201 : Int) * 879840181407200259782979432635132615683774373221001009751766348558842864774133901055979353955013770629465286931302091109649 = (399041895355887218971779213146062050517530380302717390121994676839204562529098688789045771727234778987707955197201 : Int) * 879840181407200259782979432635132615683774373221001009751766348558842864774133901055979353955013770629465286931302091109649 := rfl
  have hBridge19 : (q11EdgeS001G015082P03LogP4 * (q11EdgeS001G015082P03LogY ^ 2)) = q11EdgeS001G015082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P03LogY ^ 2) 4 q11EdgeS001G015082P03LogP4 q11EdgeS001G015082P03LogP5 q11EdgeS001G015082P03LogP4_exact hBridge19
theorem q11EdgeS001G015082P03LogP6_exact : (q11EdgeS001G015082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P03LogP6 := by
  have hBridge1 : q11EdgeS001G015082P03LogP6 = N3.frac (20951841187141164331224265913749479020688043004969832784719727868732996283284285609609956412237145335650873735454797184645263297932201441) (3414165348719732769934993702515671743459488028600781159300193480260752764713154733154135923949726606778032988229792982734922760371556663582510321121) := rfl
  have hBridge2 : q11EdgeS001G015082P03LogP5 = N3.frac (399041895355887218971779213146062050517530380302717390121994676839204562529098688789045771727234778987707955197201) (879840181407200259782979432635132615683774373221001009751766348558842864774133901055979353955013770629465286931302091109649) := rfl
  have hBridge3 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hInt4 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge8 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge10 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge9.trans hBridge8
  have hInt11 : (879840181407200259782979432635132615683774373221001009751766348558842864774133901055979353955013770629465286931302091109649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3414165348719732769934993702515671743459488028600781159300193480260752764713154733154135923949726606778032988229792982734922760371556663582510321121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (399041895355887218971779213146062050517530380302717390121994676839204562529098688789045771727234778987707955197201 : Int) * (52505367057900462476241 : Int) * (3414165348719732769934993702515671743459488028600781159300193480260752764713154733154135923949726606778032988229792982734922760371556663582510321121 : Int) = (20951841187141164331224265913749479020688043004969832784719727868732996283284285609609956412237145335650873735454797184645263297932201441 : Int) * 879840181407200259782979432635132615683774373221001009751766348558842864774133901055979353955013770629465286931302091109649 * 3880438085084019791563729 := rfl
  have hBridge15 : (q11EdgeS001G015082P03LogP5 * (q11EdgeS001G015082P03LogY ^ 2)) = N3.frac (20951841187141164331224265913749479020688043004969832784719727868732996283284285609609956412237145335650873735454797184645263297932201441) (3414165348719732769934993702515671743459488028600781159300193480260752764713154733154135923949726606778032988229792982734922760371556663582510321121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3414165348719732769934993702515671743459488028600781159300193480260752764713154733154135923949726606778032988229792982734922760371556663582510321121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3414165348719732769934993702515671743459488028600781159300193480260752764713154733154135923949726606778032988229792982734922760371556663582510321121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20951841187141164331224265913749479020688043004969832784719727868732996283284285609609956412237145335650873735454797184645263297932201441 : Int) * 3414165348719732769934993702515671743459488028600781159300193480260752764713154733154135923949726606778032988229792982734922760371556663582510321121 = (20951841187141164331224265913749479020688043004969832784719727868732996283284285609609956412237145335650873735454797184645263297932201441 : Int) * 3414165348719732769934993702515671743459488028600781159300193480260752764713154733154135923949726606778032988229792982734922760371556663582510321121 := rfl
  have hBridge19 : (q11EdgeS001G015082P03LogP5 * (q11EdgeS001G015082P03LogY ^ 2)) = q11EdgeS001G015082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P03LogY ^ 2) 5 q11EdgeS001G015082P03LogP5 q11EdgeS001G015082P03LogP6 q11EdgeS001G015082P03LogP5_exact hBridge19
def q11EdgeS001G015082P03LogPositive : QI := ⟨((158411132299 : Rat) / 137438953472), ((633644529199 : Rat) / 549755813888)⟩
theorem q11EdgeS001G015082P03LogPositive_exact : logPos q11EdgeS001G015082P03LogArgument q11EdgeS001G015082P03LogK = q11EdgeS001G015082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G015082P03LogArgument q11EdgeS001G015082P03LogK q11EdgeS001G015082P03LogDown q11EdgeS001G015082P03LogUp q11EdgeS001G015082P03LogY q11EdgeS001G015082P03LogH0 q11EdgeS001G015082P03LogP6 q11EdgeS001G015082P03LogPositive
    q11EdgeS001G015082P03LogDown_exact q11EdgeS001G015082P03LogUp_exact q11EdgeS001G015082P03LogY_exact q11EdgeS001G015082P03LogH0_exact q11EdgeS001G015082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P03LogDown = N3.frac (870371131447) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082P03LogUp = N3.frac (108796391431) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G015082P03LogY = N3.frac (-229140496329) (1969882759223) := rfl
  have hBridge7 : q11EdgeS001G015082P03LogH0 = N3.frac (340278793334112720707696173023696449818391647115554388194914321104615926736422543912059098052394196107617457001882772979719628) (338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865) := rfl
  have hBridge8 : q11EdgeS001G015082P03LogP6 = N3.frac (20951841187141164331224265913749479020688043004969832784719727868732996283284285609609956412237145335650873735454797184645263297932201441) (3414165348719732769934993702515671743459488028600781159300193480260752764713154733154135923949726606778032988229792982734922760371556663582510321121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (870371131447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870371131446 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G015082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1969882759223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1969882759222 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-229140496329 : Int) * 1 < (0 : Int) * 1969882759223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229140496328 rfl
  have hBridge16 : q11EdgeS001G015082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G015082P03LogY) = N3.frac (229140496329) (1969882759223) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-229140496329) (1969882759223))
  have hInt18 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-229140496329 : Int) * (340278793334112720707696173023696449818391647115554388194914321104615926736422543912059098052394196107617457001882772979719628 : Int) * (667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895 : Int) = (-77971651594811805549794057216783665189621503932565953726976605931541772985302162873874019056105683342858423995076234888047785811183245612 : Int) * 1969882759223 * 338738469841772100016447081564526057038253133690085388754430044195154502938041551906552051272680301692344135468551305077214865 := rfl
  have hBridge22 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogH0) = N3.frac (-77971651594811805549794057216783665189621503932565953726976605931541772985302162873874019056105683342858423995076234888047785811183245612) (667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77971651594811805549794057216783665189621503932565953726976605931541772985302162873874019056105683342858423995076234888047785811183245612 : Int) * (667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895 : Int) = (-155943303189623611099588114433567330379243007865131907453953211863083545970604325747748038112211366685716847990152469776095571622366491224 : Int) * 1 * 667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogH0)) = N3.frac (-155943303189623611099588114433567330379243007865131907453953211863083545970604325747748038112211366685716847990152469776095571622366491224) (667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3414165348719732769934993702515671743459488028600781159300193480260752764713154733154135923949726606778032988229792982734922760371556663582510321121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6725505457579583179346758053054700290405311281299043530015457840653806841668174955870611551624473936496408756758620483203952848002505681145607391494711254448983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229140496329 : Int) * (20951841187141164331224265913749479020688043004969832784719727868732996283284285609609956412237145335650873735454797184645263297932201441 : Int) * (6725505457579583179346758053054700290405311281299043530015457840653806841668174955870611551624473936496408756758620483203952848002505681145607391494711254448983 : Int) = (4800915288627910967443679643685232328165631033234484097962814650999292128731073490792217744400075611461148506004622471433647489887072037582349010089 : Int) * 1969882759223 * 3414165348719732769934993702515671743459488028600781159300193480260752764713154733154135923949726606778032988229792982734922760371556663582510321121 := rfl
  have hBridge32 : ((-q11EdgeS001G015082P03LogY) * q11EdgeS001G015082P03LogP6) = N3.frac (4800915288627910967443679643685232328165631033234484097962814650999292128731073490792217744400075611461148506004622471433647489887072037582349010089) (6725505457579583179346758053054700290405311281299043530015457840653806841668174955870611551624473936496408756758620483203952848002505681145607391494711254448983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1969882759223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-229140496329 : Int) * (-229140496329 : Int) * (3880438085084019791563729 : Int) = (52505367057900462476241 : Int) * 1969882759223 * 1969882759223 := rfl
  have hBridge37 : (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) = N3.frac (52505367057900462476241) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G015082P03LogY ^ 2) = (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogY) := pow_two q11EdgeS001G015082P03LogY
  have hBridge39 : (q11EdgeS001G015082P03LogY ^ 2) = N3.frac (52505367057900462476241) (3880438085084019791563729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3880438085084019791563729 - (52505367057900462476241 : Int) * 1) * (3880438085084019791563729 : Int) = (3827932718026119329087488 : Int) * 1 * 3880438085084019791563729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G015082P03LogY ^ 2)) = N3.frac (3827932718026119329087488) (3880438085084019791563729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6725505457579583179346758053054700290405311281299043530015457840653806841668174955870611551624473936496408756758620483203952848002505681145607391494711254448983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3880438085084019791563729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6634504100269566233709609711805828947056125061494508530196377086007898246960656054665893523411566939209159576334712024565418725380732219099417397931666913099776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3827932718026119329087488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4800915288627910967443679643685232328165631033234484097962814650999292128731073490792217744400075611461148506004622471433647489887072037582349010089 : Int) * 3880438085084019791563729 * (6634504100269566233709609711805828947056125061494508530196377086007898246960656054665893523411566939209159576334712024565418725380732219099417397931666913099776 : Int) = (4800915288627910967443679643685232328165631033234484097962814650999292128731073490792217744400075611461148506004622471433647489887072037582349010089 : Int) * 6725505457579583179346758053054700290405311281299043530015457840653806841668174955870611551624473936496408756758620483203952848002505681145607391494711254448983 * (3827932718026119329087488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G015082P03LogY) * q11EdgeS001G015082P03LogP6) / ((1 : Rat) - (q11EdgeS001G015082P03LogY ^ 2))) = N3.frac (4800915288627910967443679643685232328165631033234484097962814650999292128731073490792217744400075611461148506004622471433647489887072037582349010089) (6634504100269566233709609711805828947056125061494508530196377086007898246960656054665893523411566939209159576334712024565418725380732219099417397931666913099776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6634504100269566233709609711805828947056125061494508530196377086007898246960656054665893523411566939209159576334712024565418725380732219099417397931666913099776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3317252050134783116854804855902914473528062530747254265098188543003949123480328027332946761705783469604579788167356012282709362690366109549708698965833456549888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4800915288627910967443679643685232328165631033234484097962814650999292128731073490792217744400075611461148506004622471433647489887072037582349010089 : Int) * (3317252050134783116854804855902914473528062530747254265098188543003949123480328027332946761705783469604579788167356012282709362690366109549708698965833456549888 : Int) = (4800915288627910967443679643685232328165631033234484097962814650999292128731073490792217744400075611461148506004622471433647489887072037582349010089 : Int) * 1 * 6634504100269566233709609711805828947056125061494508530196377086007898246960656054665893523411566939209159576334712024565418725380732219099417397931666913099776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G015082P03LogY) * q11EdgeS001G015082P03LogP6) / ((1 : Rat) - (q11EdgeS001G015082P03LogY ^ 2)))) = N3.frac (4800915288627910967443679643685232328165631033234484097962814650999292128731073490792217744400075611461148506004622471433647489887072037582349010089) (3317252050134783116854804855902914473528062530747254265098188543003949123480328027332946761705783469604579788167356012282709362690366109549708698965833456549888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G015082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G015082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G015082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G015082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((108796391431 : Int) * 1099511627776 - (870371131447 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G015082P03LogUp - q11EdgeS001G015082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870371131447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (870371131447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (870371131447 : Int) = (1 : Int) * 1099511627776 * (870371131447 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G015082P03LogUp - q11EdgeS001G015082P03LogDown) / q11EdgeS001G015082P03LogDown) = N3.frac (1) (870371131447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3317252050134783116854804855902914473528062530747254265098188543003949123480328027332946761705783469604579788167356012282709362690366109549708698965833456549888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155943303189623611099588114433567330379243007865131907453953211863083545970604325747748038112211366685716847990152469776095571622366491224 : Int) * 3317252050134783116854804855902914473528062530747254265098188543003949123480328027332946761705783469604579788167356012282709362690366109549708698965833456549888 - (4800915288627910967443679643685232328165631033234484097962814650999292128731073490792217744400075611461148506004622471433647489887072037582349010089 : Int) * 667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895) * (1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880 : Int) = (-298470236220161909130332243601522019476759022736874188658962155539303312940096430196213874240429843399257585944263645608071854463189898378420607906945638508986921 : Int) * 667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895 * 3317252050134783116854804855902914473528062530747254265098188543003949123480328027332946761705783469604579788167356012282709362690366109549708698965833456549888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P03LogY) * q11EdgeS001G015082P03LogP6) / ((1 : Rat) - (q11EdgeS001G015082P03LogY ^ 2))))) = N3.frac (-298470236220161909130332243601522019476759022736874188658962155539303312940096430196213874240429843399257585944263645608071854463189898378420607906945638508986921) (1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G015082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (121797756128491544722471224739324767332868964608926095205574282556201974157326344539946031881020225124145814747279364083179769958094687669433388624367321088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-298470236220161909130332243601522019476759022736874188658962155539303312940096430196213874240429843399257585944263645608071854463189898378420607906945638508986921 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880) * (121797756128491544722471224739324767332868964608926095205574282556201974157326344539946031881020225124145814747279364083179769958094687669433388624367321088000000000000000000000 : Int) = (140383202668495941483422182871240845576293276348318514601409175018997556156135626046551635655453404125737204068892334662000352728762951051955405205118888063643996126777400905767 : Int) * 1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P03LogY) * q11EdgeS001G015082P03LogP6) / ((1 : Rat) - (q11EdgeS001G015082P03LogY ^ 2))))) + ((q11EdgeS001G015082P03LogK : Rat) * L2.lo)) = N3.frac (140383202668495941483422182871240845576293276348318514601409175018997556156135626046551635655453404125737204068892334662000352728762951051955405205118888063643996126777400905767) (121797756128491544722471224739324767332868964608926095205574282556201974157326344539946031881020225124145814747279364083179769958094687669433388624367321088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3317252050134783116854804855902914473528062530747254265098188543003949123480328027332946761705783469604579788167356012282709362690366109549708698965833456549888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155943303189623611099588114433567330379243007865131907453953211863083545970604325747748038112211366685716847990152469776095571622366491224 : Int) * 3317252050134783116854804855902914473528062530747254265098188543003949123480328027332946761705783469604579788167356012282709362690366109549708698965833456549888 + (4800915288627910967443679643685232328165631033234484097962814650999292128731073490792217744400075611461148506004622471433647489887072037582349010089 : Int) * 667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895) * (1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880 : Int) = (-298470236216465204358088752156590386151121393844186652763371602783871945658826975257090947652519835736069527723438561258448295160185989811207562438007229771218391 : Int) * 667275071626886996604337900713494324954794762253351705358053270623880786534382352481503731013298041456474942031652344788041667334231449895 * 3317252050134783116854804855902914473528062530747254265098188543003949123480328027332946761705783469604579788167356012282709362690366109549708698965833456549888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P03LogY) * q11EdgeS001G015082P03LogP6) / ((1 : Rat) - (q11EdgeS001G015082P03LogY ^ 2))))) = N3.frac (-298470236216465204358088752156590386151121393844186652763371602783871945658826975257090947652519835736069527723438561258448295160185989811207562438007229771218391) (1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870371131447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-298470236216465204358088752156590386151121393844186652763371602783871945658826975257090947652519835736069527723438561258448295160185989811207562438007229771218391 : Int) * 870371131447 + (1 : Int) * 1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880) * (1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880 : Int) = (-298470236214997850957731101128262299451448944210106683390049239473331828273838607643769767808184423015632230556510478271711940539920336044507614621767261702651351 : Int) * 1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880 * 870371131447 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P03LogY) * q11EdgeS001G015082P03LogP6) / ((1 : Rat) - (q11EdgeS001G015082P03LogY ^ 2))))) + ((q11EdgeS001G015082P03LogUp - q11EdgeS001G015082P03LogDown) / q11EdgeS001G015082P03LogDown)) = N3.frac (-298470236214997850957731101128262299451448944210106683390049239473331828273838607643769767808184423015632230556510478271711940539920336044507614621767261702651351) (1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G015082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (121797756128491544722471224739324767332868964608926095205574282556201974157326344539946031881020225124145814747279364083179769958094687669433388624367321088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-298470236214997850957731101128262299451448944210106683390049239473331828273838607643769767808184423015632230556510478271711940539920336044507614621767261702651351 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880) * (121797756128491544722471224739324767332868964608926095205574282556201974157326344539946031881020225124145814747279364083179769958094687669433388624367321088000000000000000000000 : Int) = (140383202668988424448429528695660201257263304106517514904060534979043072213186657896465914377961383801475703175706396838509775065356428917495974462325800935070468380405530079193 : Int) * 1277142039301891499989099869522622072308304074337692892062802589056520412539926290523184503256726635797763218444432064728843104635790952176637849101845880771706880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P03LogY) * q11EdgeS001G015082P03LogP6) / ((1 : Rat) - (q11EdgeS001G015082P03LogY ^ 2))))) + ((q11EdgeS001G015082P03LogUp - q11EdgeS001G015082P03LogDown) / q11EdgeS001G015082P03LogDown)) + ((q11EdgeS001G015082P03LogK : Rat) * L2.hi)) = N3.frac (140383202668988424448429528695660201257263304106517514904060534979043072213186657896465914377961383801475703175706396838509775065356428917495974462325800935070468380405530079193) (121797756128491544722471224739324767332868964608926095205574282556201974157326344539946031881020225124145814747279364083179769958094687669433388624367321088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (121797756128491544722471224739324767332868964608926095205574282556201974157326344539946031881020225124145814747279364083179769958094687669433388624367321088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1267289058392 : Int) * 121797756128491544722471224739324767332868964608926095205574282556201974157326344539946031881020225124145814747279364083179769958094687669433388624367321088000000000000000000000 ≤ (140383202668495941483422182871240845576293276348318514601409175018997556156135626046551635655453404125737204068892334662000352728762951051955405205118888063643996126777400905767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111582459413053044571267489372877682937967438524247638299128043389030963985235298167919387723056547403568576759519565631329691003327094901665254113301897026459331110410955784192 rfl
  have hInt115 : (140383202668495941483422182871240845576293276348318514601409175018997556156135626046551635655453404125737204068892334662000352728762951051955405205118888063643996126777400905767 : Int) * 1099511627776 < ((1267289058392 : Int)+1) * 121797756128491544722471224739324767332868964608926095205574282556201974157326344539946031881020225124145814747279364083179769958094687669433388624367321088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10215296715438500151203735366447084394901526084678456906446239167171010172091046372026644157963677720577237987759798451850078954767592767768134511065424061540668889589044215807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P03LogY) * q11EdgeS001G015082P03LogP6) / ((1 : Rat) - (q11EdgeS001G015082P03LogY ^ 2))))) + ((q11EdgeS001G015082P03LogK : Rat) * L2.lo))) = N3.frac (1267289058392) 1099511627776 := root129_rdn_cert (1267289058392 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (121797756128491544722471224739324767332868964608926095205574282556201974157326344539946031881020225124145814747279364083179769958094687669433388624367321088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1267289058398 : Int)-1) * 121797756128491544722471224739324767332868964608926095205574282556201974157326344539946031881020225124145814747279364083179769958094687669433388624367321088000000000000000000000 < (140383202668988424448429528695660201257263304106517514904060534979043072213186657896465914377961383801475703175706396838509775065356428917495974462325800935070468380405530079193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44084425277772976163593820500722013358909568383730600561012313546146404798272699717899770738317229627091100083871128324779059938391018711734301493391998270422760365625618464767 rfl
  have hInt119 : (140383202668988424448429528695660201257263304106517514904060534979043072213186657896465914377961383801475703175706396838509775065356428917495974462325800935070468380405530079193 : Int) * 1099511627776 ≤ (1267289058398 : Int) * 121797756128491544722471224739324767332868964608926095205574282556201974157326344539946031881020225124145814747279364083179769958094687669433388624367321088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77713330850718568558877404238602753973959396225195494644561969010055569359053644822046261142702995497054714663408235758400710019703668957699087130975322817577239634374381535232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P03LogY) * q11EdgeS001G015082P03LogP6) / ((1 : Rat) - (q11EdgeS001G015082P03LogY ^ 2))))) + ((q11EdgeS001G015082P03LogUp - q11EdgeS001G015082P03LogDown) / q11EdgeS001G015082P03LogDown)) + ((q11EdgeS001G015082P03LogK : Rat) * L2.hi))) = N3.frac (1267289058398) 1099511627776 := root129_rup_cert (1267289058398 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G015082P03LogPositive.lo = N3.frac (158411132299) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G015082P03LogPositive.hi = N3.frac (633644529199) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1267289058392 : Int) * 137438953472 = (158411132299 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G015082P03LogY) * q11EdgeS001G015082P03LogP6) / ((1 : Rat) - (q11EdgeS001G015082P03LogY ^ 2))))) + ((q11EdgeS001G015082P03LogK : Rat) * L2.lo))) = q11EdgeS001G015082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1267289058398 : Int) * 549755813888 = (633644529199 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G015082P03LogY * q11EdgeS001G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G015082P03LogY) * q11EdgeS001G015082P03LogP6) / ((1 : Rat) - (q11EdgeS001G015082P03LogY ^ 2))))) + ((q11EdgeS001G015082P03LogUp - q11EdgeS001G015082P03LogDown) / q11EdgeS001G015082P03LogDown)) + ((q11EdgeS001G015082P03LogK : Rat) * L2.hi))) = q11EdgeS001G015082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G015082P03LogValue : QI := ⟨((158411132299 : Rat) / 137438953472), ((633644529199 : Rat) / 549755813888)⟩
theorem q11EdgeS001G015082P03LogValue_exact : logI q11EdgeS001G015082P03LogArgument = q11EdgeS001G015082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G015082P03LogArgument q11EdgeS001G015082P03LogK q11EdgeS001G015082P03LogPositive q11EdgeS001G015082P03LogValue q11EdgeS001G015082P03LogK_exact q11EdgeS001G015082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P03LogArgument = N3.frac (4965455053048818522281516207450303393180241) (1568174589770995146019745258073657001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568174589770995146019745258073657001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568174589770995146019745258073657001562499 rfl
  have hInt7 : (0 : Int) * 1568174589770995146019745258073657001562500 < (4965455053048818522281516207450303393180241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4965455053048818522281516207450303393180240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G015082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P03LogPositive.lo = N3.frac (158411132299) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G015082P03LogPositive.hi = N3.frac (633644529199) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G015082P03LogValue.lo = N3.frac (158411132299) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G015082P03LogValue.hi = N3.frac (633644529199) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (158411132299 : Int) * 137438953472 = (158411132299 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G015082P03LogPositive.lo = q11EdgeS001G015082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (633644529199 : Int) * 549755813888 = (633644529199 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G015082P03LogPositive.hi = q11EdgeS001G015082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G015082P03AtanMagnitude : Rat := ((741664005963206717693 : Rat) / 40641485887500000000)
def q11EdgeS001G015082P03AtanReduced : Rat := ((40641485887500000000 : Rat) / 741664005963206717693)
def q11EdgeS001G015082P03AtanRatio : Rat := ((40641485887500000000 : Rat) / 741664005963206717693)
def q11EdgeS001G015082P03AtanDown : Rat := ((60250714533 : Rat) / 1099511627776)
def q11EdgeS001G015082P03AtanUp : Rat := ((30125357267 : Rat) / 549755813888)
def q11EdgeS001G015082P03AtanIndex : Nat := 0
theorem q11EdgeS001G015082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G015082P03AtanArgument = q11EdgeS001G015082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G015082P03AtanArgument = N3.frac (741664005963206717693) (40641485887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40641485887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40641485887499999999 rfl
  have hInt5 : (0 : Int) * 40641485887500000000 ≤ (741664005963206717693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741664005963206717693 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G015082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G015082P03AtanMagnitude = N3.frac (741664005963206717693) (40641485887500000000) := rfl
  have hInt8 : (40641485887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40641485887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (741664005963206717693 : Int) * 40641485887500000000 = (741664005963206717693 : Int) * 40641485887500000000 := rfl
  have hBridge11 : q11EdgeS001G015082P03AtanArgument = q11EdgeS001G015082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G015082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G015082P03AtanMagnitude = q11EdgeS001G015082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G015082P03AtanMagnitude = N3.frac (741664005963206717693) (40641485887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40641485887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40641485887499999999 rfl
  have hInt5 : (1 : Int) * 40641485887500000000 < (741664005963206717693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701022520075706717692 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G015082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40641485887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (741664005963206717693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (741664005963206717693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40641485887500000000 * (741664005963206717693 : Int) = (40641485887500000000 : Int) * 1 * (741664005963206717693 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G015082P03AtanMagnitude) = N3.frac (40641485887500000000) (741664005963206717693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G015082P03AtanReduced = N3.frac (40641485887500000000) (741664005963206717693) := rfl
  have hInt14 : (741664005963206717693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (741664005963206717693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40641485887500000000 : Int) * 741664005963206717693 = (40641485887500000000 : Int) * 741664005963206717693 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G015082P03AtanMagnitude) = q11EdgeS001G015082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G015082P03AtanIndex_exact : atIdx q11EdgeS001G015082P03AtanReduced = q11EdgeS001G015082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G015082P03AtanReduced = N3.frac (40641485887500000000) (741664005963206717693) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (741664005963206717693 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741664005963206717692 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (40641485887500000000 : Int) * 8 < (1 : Int) * 741664005963206717693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416532118863206717692 rfl
  have hBridge13 : q11EdgeS001G015082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G015082P03AtanIndex]
theorem q11EdgeS001G015082P03AtanRatio_exact : (q11EdgeS001G015082P03AtanReduced - (q11EdgeS001G015082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G015082P03AtanReduced * ((q11EdgeS001G015082P03AtanIndex : Rat) / 4)) = q11EdgeS001G015082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G015082P03AtanReduced = N3.frac (40641485887500000000) (741664005963206717693) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G015082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G015082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G015082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G015082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (741664005963206717693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (741664005963206717693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40641485887500000000 : Int) * 1 - (0 : Int) * 741664005963206717693) * (741664005963206717693 : Int) = (40641485887500000000 : Int) * 741664005963206717693 * 1 := rfl
  have hBridge16 : (q11EdgeS001G015082P03AtanReduced - ((q11EdgeS001G015082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (40641485887500000000) (741664005963206717693) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (741664005963206717693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40641485887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 741664005963206717693 * 1 := rfl
  have hBridge22 : (q11EdgeS001G015082P03AtanReduced * ((q11EdgeS001G015082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G015082P03AtanReduced * ((q11EdgeS001G015082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (741664005963206717693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (741664005963206717693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (40641485887500000000 : Int) * 1 * (741664005963206717693 : Int) = (40641485887500000000 : Int) * 741664005963206717693 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P03AtanReduced - ((q11EdgeS001G015082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P03AtanReduced * ((q11EdgeS001G015082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (40641485887500000000) (741664005963206717693) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G015082P03AtanRatio = N3.frac (40641485887500000000) (741664005963206717693) := rfl
  have hInt35 : (741664005963206717693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (741664005963206717693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (40641485887500000000 : Int) * 741664005963206717693 = (40641485887500000000 : Int) * 741664005963206717693 := rfl
  have hBridge38 : ((q11EdgeS001G015082P03AtanReduced - ((q11EdgeS001G015082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G015082P03AtanReduced * ((q11EdgeS001G015082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G015082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G015082P03AtanDown_exact : rdn q11EdgeS001G015082P03AtanRatio = q11EdgeS001G015082P03AtanDown := by
  have hBridge1 : q11EdgeS001G015082P03AtanRatio = N3.frac (40641485887500000000) (741664005963206717693) := rfl
  have hInt2 : 0 < (741664005963206717693 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60250714533 : Int) * 741664005963206717693 ≤ (40641485887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 710079362211136667631 rfl
  have hInt4 : (40641485887500000000 : Int) * 1099511627776 < ((60250714533 : Int)+1) * 741664005963206717693 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31584643752070050061 rfl
  have hBridge5 : (rdn q11EdgeS001G015082P03AtanRatio) = N3.frac (60250714533) 1099511627776 := root129_rdn_cert (60250714533 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60250714533 : Int) * 1099511627776 = (60250714533 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G015082P03AtanRatio) = q11EdgeS001G015082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G015082P03AtanUp_exact : rup q11EdgeS001G015082P03AtanRatio = q11EdgeS001G015082P03AtanUp := by
  have hBridge1 : q11EdgeS001G015082P03AtanRatio = N3.frac (40641485887500000000) (741664005963206717693) := rfl
  have hInt2 : 0 < (741664005963206717693 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60250714534 : Int)-1) * 741664005963206717693 < (40641485887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 710079362211136667630 rfl
  have hInt4 : (40641485887500000000 : Int) * 1099511627776 ≤ (60250714534 : Int) * 741664005963206717693 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31584643752070050062 rfl
  have hBridge5 : (rup q11EdgeS001G015082P03AtanRatio) = N3.frac (60250714534) 1099511627776 := root129_rup_cert (60250714534 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G015082P03AtanUp = N3.frac (30125357267) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60250714534 : Int) * 549755813888 = (30125357267 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G015082P03AtanRatio) = q11EdgeS001G015082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G015082P03AtanH0 : Rat := ((993172901759372918949691782209677558889876483080459365117453783962267105812163034110519722741955150228960282633902029953077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G015082P03AtanH1 : Rat := ((820876564346361602466302046370325159291855921526574605049728998439489471031934053450615712441645641 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G015082P03AtanH2 : Rat := ((135756103068005794785608376525361420584533378577866637391473443450231098757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G015082P03AtanH3 : Rat := ((16039063513295005159438138293946846180389819658391 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G015082P03AtanH4 : Rat := ((13265512678345287405095135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G015082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G015082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G015082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G015082P03AtanP1 : Rat := ((3630148601737057408089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G015082P03AtanP2 : Rat := ((13177978870693513039205192489796874682631921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G015082P03AtanP3 : Rat := ((47838021571168543209330955671354335620488600047765949157075008969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G015082P03AtanP4 : Rat := ((173659127116444677253911976785199433174922939916596028622971505141502462816247568150241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G015082P03AtanP5 : Rat := ((630408437480639555350629974609464695590992931533898792235070112544807705815354572016803056020607019600699449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G015082P03AtanP6 : Rat := ((2288476307843586855408268058581998566737497787148720120878024711037074539439094455448931015574951949200781559848151604611430442961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G015082P03AtanH6_exact : hsum (-q11EdgeS001G015082P03AtanDown ^ 2) 6 0 = q11EdgeS001G015082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge8 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (-3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G015082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G015082P03AtanH5_exact : hsum (-q11EdgeS001G015082P03AtanDown ^ 2) 5 1 = q11EdgeS001G015082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge8 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (-3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3630148601737057408089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH6)) = q11EdgeS001G015082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P03AtanDown ^ 2) 5 0 q11EdgeS001G015082P03AtanH6 q11EdgeS001G015082P03AtanH5 q11EdgeS001G015082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8e4b430894ed9f87 : q11EdgeS001G015082P03AtanH4 = N3.frac (13265512678345287405095135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanH4_exact : hsum (-q11EdgeS001G015082P03AtanDown ^ 2) 4 2 = q11EdgeS001G015082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge8 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (-3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P03AtanH4 = N3.frac (13265512678345287405095135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e4b430894ed9f87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3630148601737057408089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3630148601737057408089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH5) = N3.frac (-3630148601737057408089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3630148601737057408089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265512678345287405095135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH5)) = N3.frac (13265512678345287405095135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265512678345287405095135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265512678345287405095135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH5)) = q11EdgeS001G015082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P03AtanDown ^ 2) 4 1 q11EdgeS001G015082P03AtanH5 q11EdgeS001G015082P03AtanH4 q11EdgeS001G015082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fdff2874f3627e17 : q11EdgeS001G015082P03AtanH3 = N3.frac (16039063513295005159438138293946846180389819658391) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanH3_exact : hsum (-q11EdgeS001G015082P03AtanDown ^ 2) 3 3 = q11EdgeS001G015082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge8 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (-3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P03AtanH3 = N3.frac (16039063513295005159438138293946846180389819658391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fdff2874f3627e17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P03AtanH4 = N3.frac (13265512678345287405095135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e4b430894ed9f87
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3630148601737057408089 : Int) * (13265512678345287405095135 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5350642477846705828913552276038147975062616335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH4) = N3.frac (-5350642477846705828913552276038147975062616335) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5350642477846705828913552276038147975062616335 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16039063513295005159438138293946846180389819658391 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH4)) = N3.frac (16039063513295005159438138293946846180389819658391) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16039063513295005159438138293946846180389819658391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16039063513295005159438138293946846180389819658391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH4)) = q11EdgeS001G015082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P03AtanDown ^ 2) 3 2 q11EdgeS001G015082P03AtanH4 q11EdgeS001G015082P03AtanH3 q11EdgeS001G015082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_56b6961f78d66038 : q11EdgeS001G015082P03AtanH2 = N3.frac (135756103068005794785608376525361420584533378577866637391473443450231098757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanH2_exact : hsum (-q11EdgeS001G015082P03AtanDown ^ 2) 2 4 = q11EdgeS001G015082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge8 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (-3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P03AtanH2 = N3.frac (135756103068005794785608376525361420584533378577866637391473443450231098757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_56b6961f78d66038
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P03AtanH3 = N3.frac (16039063513295005159438138293946846180389819658391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fdff2874f3627e17
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3630148601737057408089 : Int) * (16039063513295005159438138293946846180389819658391 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-58224183985959718461106206368661026836576296311204476778046809860124799 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH3) = N3.frac (-58224183985959718461106206368661026836576296311204476778046809860124799) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-58224183985959718461106206368661026836576296311204476778046809860124799 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135756103068005794785608376525361420584533378577866637391473443450231098757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH3)) = N3.frac (135756103068005794785608376525361420584533378577866637391473443450231098757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135756103068005794785608376525361420584533378577866637391473443450231098757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135756103068005794785608376525361420584533378577866637391473443450231098757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH3)) = q11EdgeS001G015082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P03AtanDown ^ 2) 2 3 q11EdgeS001G015082P03AtanH3 q11EdgeS001G015082P03AtanH2 q11EdgeS001G015082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_795e14013588d1d8 : q11EdgeS001G015082P03AtanH1 = N3.frac (820876564346361602466302046370325159291855921526574605049728998439489471031934053450615712441645641) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanH1_exact : hsum (-q11EdgeS001G015082P03AtanDown ^ 2) 1 5 = q11EdgeS001G015082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge8 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (-3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P03AtanH1 = N3.frac (820876564346361602466302046370325159291855921526574605049728998439489471031934053450615712441645641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_795e14013588d1d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P03AtanH2 = N3.frac (135756103068005794785608376525361420584533378577866637391473443450231098757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_56b6961f78d66038
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3630148601737057408089 : Int) * (135756103068005794785608376525361420584533378577866637391473443450231098757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-492814827729593085260436834984134943395106526912237126627340190688374464537519436074897009645373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH2) = N3.frac (-492814827729593085260436834984134943395106526912237126627340190688374464537519436074897009645373) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-492814827729593085260436834984134943395106526912237126627340190688374464537519436074897009645373 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820876564346361602466302046370325159291855921526574605049728998439489471031934053450615712441645641 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH2)) = N3.frac (820876564346361602466302046370325159291855921526574605049728998439489471031934053450615712441645641) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820876564346361602466302046370325159291855921526574605049728998439489471031934053450615712441645641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820876564346361602466302046370325159291855921526574605049728998439489471031934053450615712441645641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH2)) = q11EdgeS001G015082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P03AtanDown ^ 2) 1 4 q11EdgeS001G015082P03AtanH2 q11EdgeS001G015082P03AtanH1 q11EdgeS001G015082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d53011fe83d289ba : q11EdgeS001G015082P03AtanH0 = N3.frac (993172901759372918949691782209677558889876483080459365117453783962267105812163034110519722741955150228960282633902029953077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanH0_exact : hsum (-q11EdgeS001G015082P03AtanDown ^ 2) 0 6 = q11EdgeS001G015082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge8 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (-3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G015082P03AtanH0 = N3.frac (993172901759372918949691782209677558889876483080459365117453783962267105812163034110519722741955150228960282633902029953077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d53011fe83d289ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G015082P03AtanH1 = N3.frac (820876564346361602466302046370325159291855921526574605049728998439489471031934053450615712441645641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_795e14013588d1d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3630148601737057408089 : Int) * (820876564346361602466302046370325159291855921526574605049728998439489471031934053450615712441645641 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-993301304086888067837099011482012727060247158791687322350068305882228664320825821893738270897914873862438575605754996683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH1) = N3.frac (-993301304086888067837099011482012727060247158791687322350068305882228664320825821893738270897914873862438575605754996683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-993301304086888067837099011482012727060247158791687322350068305882228664320825821893738270897914873862438575605754996683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993172901759372918949691782209677558889876483080459365117453783962267105812163034110519722741955150228960282633902029953077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH1)) = N3.frac (993172901759372918949691782209677558889876483080459365117453783962267105812163034110519722741955150228960282633902029953077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993172901759372918949691782209677558889876483080459365117453783962267105812163034110519722741955150228960282633902029953077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993172901759372918949691782209677558889876483080459365117453783962267105812163034110519722741955150228960282633902029953077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G015082P03AtanDown ^ 2)) * q11EdgeS001G015082P03AtanH1)) = q11EdgeS001G015082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G015082P03AtanDown ^ 2) 0 5 q11EdgeS001G015082P03AtanH1 q11EdgeS001G015082P03AtanH0 q11EdgeS001G015082P03AtanH1_exact hBridge33
theorem q11EdgeS001G015082P03AtanP0_exact : (q11EdgeS001G015082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G015082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G015082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G015082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c847751fe814b640 : q11EdgeS001G015082P03AtanP1 = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanP1_exact : (q11EdgeS001G015082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G015082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G015082P03AtanP1 = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c847751fe814b640
  have hBridge2 : q11EdgeS001G015082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge10 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3630148601737057408089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P03AtanP0 * (q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3630148601737057408089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3630148601737057408089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P03AtanP0 * (q11EdgeS001G015082P03AtanDown ^ 2)) = q11EdgeS001G015082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P03AtanDown ^ 2) 0 q11EdgeS001G015082P03AtanP0 q11EdgeS001G015082P03AtanP1 q11EdgeS001G015082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_390150d1876237e4 : q11EdgeS001G015082P03AtanP2 = N3.frac (13177978870693513039205192489796874682631921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanP2_exact : (q11EdgeS001G015082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G015082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G015082P03AtanP2 = N3.frac (13177978870693513039205192489796874682631921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_390150d1876237e4
  have hBridge2 : q11EdgeS001G015082P03AtanP1 = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c847751fe814b640
  have hBridge3 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge10 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3630148601737057408089 : Int) * (3630148601737057408089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13177978870693513039205192489796874682631921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P03AtanP1 * (q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (13177978870693513039205192489796874682631921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13177978870693513039205192489796874682631921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13177978870693513039205192489796874682631921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P03AtanP1 * (q11EdgeS001G015082P03AtanDown ^ 2)) = q11EdgeS001G015082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P03AtanDown ^ 2) 1 q11EdgeS001G015082P03AtanP1 q11EdgeS001G015082P03AtanP2 q11EdgeS001G015082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a3543da8dbebeab3 : q11EdgeS001G015082P03AtanP3 = N3.frac (47838021571168543209330955671354335620488600047765949157075008969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanP3_exact : (q11EdgeS001G015082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G015082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G015082P03AtanP3 = N3.frac (47838021571168543209330955671354335620488600047765949157075008969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a3543da8dbebeab3
  have hBridge2 : q11EdgeS001G015082P03AtanP2 = N3.frac (13177978870693513039205192489796874682631921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_390150d1876237e4
  have hBridge3 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge10 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13177978870693513039205192489796874682631921 : Int) * (3630148601737057408089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (47838021571168543209330955671354335620488600047765949157075008969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P03AtanP2 * (q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (47838021571168543209330955671354335620488600047765949157075008969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47838021571168543209330955671354335620488600047765949157075008969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (47838021571168543209330955671354335620488600047765949157075008969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P03AtanP2 * (q11EdgeS001G015082P03AtanDown ^ 2)) = q11EdgeS001G015082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P03AtanDown ^ 2) 2 q11EdgeS001G015082P03AtanP2 q11EdgeS001G015082P03AtanP3 q11EdgeS001G015082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9eecbddc8132437f : q11EdgeS001G015082P03AtanP4 = N3.frac (173659127116444677253911976785199433174922939916596028622971505141502462816247568150241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanP4_exact : (q11EdgeS001G015082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G015082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G015082P03AtanP4 = N3.frac (173659127116444677253911976785199433174922939916596028622971505141502462816247568150241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9eecbddc8132437f
  have hBridge2 : q11EdgeS001G015082P03AtanP3 = N3.frac (47838021571168543209330955671354335620488600047765949157075008969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a3543da8dbebeab3
  have hBridge3 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge10 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47838021571168543209330955671354335620488600047765949157075008969 : Int) * (3630148601737057408089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (173659127116444677253911976785199433174922939916596028622971505141502462816247568150241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P03AtanP3 * (q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (173659127116444677253911976785199433174922939916596028622971505141502462816247568150241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173659127116444677253911976785199433174922939916596028622971505141502462816247568150241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (173659127116444677253911976785199433174922939916596028622971505141502462816247568150241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P03AtanP3 * (q11EdgeS001G015082P03AtanDown ^ 2)) = q11EdgeS001G015082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P03AtanDown ^ 2) 3 q11EdgeS001G015082P03AtanP3 q11EdgeS001G015082P03AtanP4 q11EdgeS001G015082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a1eccc8df216395 : q11EdgeS001G015082P03AtanP5 = N3.frac (630408437480639555350629974609464695590992931533898792235070112544807705815354572016803056020607019600699449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanP5_exact : (q11EdgeS001G015082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G015082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G015082P03AtanP5 = N3.frac (630408437480639555350629974609464695590992931533898792235070112544807705815354572016803056020607019600699449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a1eccc8df216395
  have hBridge2 : q11EdgeS001G015082P03AtanP4 = N3.frac (173659127116444677253911976785199433174922939916596028622971505141502462816247568150241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9eecbddc8132437f
  have hBridge3 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge10 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173659127116444677253911976785199433174922939916596028622971505141502462816247568150241 : Int) * (3630148601737057408089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (630408437480639555350629974609464695590992931533898792235070112544807705815354572016803056020607019600699449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P03AtanP4 * (q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (630408437480639555350629974609464695590992931533898792235070112544807705815354572016803056020607019600699449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (630408437480639555350629974609464695590992931533898792235070112544807705815354572016803056020607019600699449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (630408437480639555350629974609464695590992931533898792235070112544807705815354572016803056020607019600699449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P03AtanP4 * (q11EdgeS001G015082P03AtanDown ^ 2)) = q11EdgeS001G015082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P03AtanDown ^ 2) 4 q11EdgeS001G015082P03AtanP4 q11EdgeS001G015082P03AtanP5 q11EdgeS001G015082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a34886956a42f68 : q11EdgeS001G015082P03AtanP6 = N3.frac (2288476307843586855408268058581998566737497787148720120878024711037074539439094455448931015574951949200781559848151604611430442961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanP6_exact : (q11EdgeS001G015082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G015082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G015082P03AtanP6 = N3.frac (2288476307843586855408268058581998566737497787148720120878024711037074539439094455448931015574951949200781559848151604611430442961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a34886956a42f68
  have hBridge2 : q11EdgeS001G015082P03AtanP5 = N3.frac (630408437480639555350629974609464695590992931533898792235070112544807705815354572016803056020607019600699449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9a1eccc8df216395
  have hBridge3 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60250714533 : Int) * (60250714533 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3630148601737057408089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G015082P03AtanDown ^ 2) = (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanDown) := pow_two q11EdgeS001G015082P03AtanDown
  have hBridge10 : (q11EdgeS001G015082P03AtanDown ^ 2) = N3.frac (3630148601737057408089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (630408437480639555350629974609464695590992931533898792235070112544807705815354572016803056020607019600699449 : Int) * (3630148601737057408089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2288476307843586855408268058581998566737497787148720120878024711037074539439094455448931015574951949200781559848151604611430442961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G015082P03AtanP5 * (q11EdgeS001G015082P03AtanDown ^ 2)) = N3.frac (2288476307843586855408268058581998566737497787148720120878024711037074539439094455448931015574951949200781559848151604611430442961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2288476307843586855408268058581998566737497787148720120878024711037074539439094455448931015574951949200781559848151604611430442961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2288476307843586855408268058581998566737497787148720120878024711037074539439094455448931015574951949200781559848151604611430442961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G015082P03AtanP5 * (q11EdgeS001G015082P03AtanDown ^ 2)) = q11EdgeS001G015082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G015082P03AtanDown ^ 2) 5 q11EdgeS001G015082P03AtanP5 q11EdgeS001G015082P03AtanP6 q11EdgeS001G015082P03AtanP5_exact hBridge19
def q11EdgeS001G015082P03AtanSeries : QI := ⟨((940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803 : Rat) / (5005 * 2 ^ 520)), ((940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G015082P03AtanShifted : QI := ⟨((940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803 : Rat) / (5005 * 2 ^ 520)), ((940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G015082P03AtanPositive : QI := ⟨((496759750116026310855654452985167568810740583401177494936633372457712399627181391268514251128894092650123916477274903256492201479488486452758170876811274052140450863161187423 : Rat) / (95462799072265625 * 2 ^ 520)), ((496759750116324323736926264111726637242399317238203848916021433911912702598182362993007053300700607091824291442368717847048072540393642251848260152497464295682069830770451361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G015082P03AtanValue : QI := ⟨((833459154971 : Rat) / 549755813888), ((208364788743 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_271ba357d42a29ca : q11EdgeS001G015082P03AtanSeries.lo = N3.frac (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5728e757b5597f47 : q11EdgeS001G015082P03AtanSeries.hi = N3.frac (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanSeries_exact : atser q11EdgeS001G015082P03AtanRatio = q11EdgeS001G015082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G015082P03AtanRatio q11EdgeS001G015082P03AtanDown q11EdgeS001G015082P03AtanUp q11EdgeS001G015082P03AtanH0 q11EdgeS001G015082P03AtanP6 q11EdgeS001G015082P03AtanSeries
    q11EdgeS001G015082P03AtanDown_exact q11EdgeS001G015082P03AtanUp_exact q11EdgeS001G015082P03AtanH0_exact q11EdgeS001G015082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P03AtanDown = N3.frac (60250714533) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G015082P03AtanUp = N3.frac (30125357267) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G015082P03AtanH0 = N3.frac (993172901759372918949691782209677558889876483080459365117453783962267105812163034110519722741955150228960282633902029953077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d53011fe83d289ba
  have hBridge7 : q11EdgeS001G015082P03AtanP6 = N3.frac (2288476307843586855408268058581998566737497787148720120878024711037074539439094455448931015574951949200781559848151604611430442961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a34886956a42f68
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (60250714533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60250714533 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G015082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (60250714533 : Int) * (993172901759372918949691782209677558889876483080459365117453783962267105812163034110519722741955150228960282633902029953077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (59839376985815231196728825758251290550650244365710761678198125953331209035784740087448065387191847778734215578370228554592057711968041 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanH0) = N3.frac (59839376985815231196728825758251290550650244365710761678198125953331209035784740087448065387191847778734215578370228554592057711968041) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60250714533 : Int) * (2288476307843586855408268058581998566737497787148720120878024711037074539439094455448931015574951949200781559848151604611430442961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (137882332739417780439994705965566116417116128320216732019335120177614592455187329975276628979416206756488207262901437157149182007628950252213 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanP6) = N3.frac (137882332739417780439994705965566116417116128320216732019335120177614592455187329975276628979416206756488207262901437157149182007628950252213) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137882332739417780439994705965566116417116128320216732019335120177614592455187329975276628979416206756488207262901437157149182007628950252213 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (137882332739417780439994705965566116417116128320216732019335120177614592455187329975276628979416206756488207262901437157149182007628950252213 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanP6) / (13 : Rat)) = N3.frac (137882332739417780439994705965566116417116128320216732019335120177614592455187329975276628979416206756488207262901437157149182007628950252213) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((59839376985815231196728825758251290550650244365710761678198125953331209035784740087448065387191847778734215578370228554592057711968041 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (137882332739417780439994705965566116417116128320216732019335120177614592455187329975276628979416206756488207262901437157149182007628950252213 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanH0) - ((q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanP6) / (13 : Rat))) = N3.frac (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((59839376985815231196728825758251290550650244365710761678198125953331209035784740087448065387191847778734215578370228554592057711968041 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (137882332739417780439994705965566116417116128320216732019335120177614592455187329975276628979416206756488207262901437157149182007628950252213 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (940437782281470989520438443027168399059481461728833422388574995893556067472815865781551092612909795966565585477844403160537371180051259540245622650599252277813 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanH0) + ((q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanP6) / (13 : Rat))) = N3.frac (940437782281470989520438443027168399059481461728833422388574995893556067472815865781551092612909795966565585477844403160537371180051259540245622650599252277813) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30125357267 : Int) * 1099511627776 - (60250714533 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G015082P03AtanUp - q11EdgeS001G015082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((940437782281470989520438443027168399059481461728833422388574995893556067472815865781551092612909795966565585477844403160537371180051259540245622650599252277813 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanH0) + ((q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P03AtanUp - q11EdgeS001G015082P03AtanDown)) = N3.frac (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G015082P03AtanSeries.lo = N3.frac (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_271ba357d42a29ca
  have hBridge52 : q11EdgeS001G015082P03AtanSeries.hi = N3.frac (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5728e757b5597f47
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanH0) - ((q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanP6) / (13 : Rat))) = q11EdgeS001G015082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanH0) + ((q11EdgeS001G015082P03AtanDown * q11EdgeS001G015082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G015082P03AtanUp - q11EdgeS001G015082P03AtanDown)) = q11EdgeS001G015082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f15a90b22063021d : q11EdgeS001G015082P03AtanShifted.lo = N3.frac (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10147e69b5b72dac : q11EdgeS001G015082P03AtanShifted.hi = N3.frac (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanShifted_exact : atanS q11EdgeS001G015082P03AtanReduced = q11EdgeS001G015082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G015082P03AtanReduced q11EdgeS001G015082P03AtanRatio q11EdgeS001G015082P03AtanIndex q11EdgeS001G015082P03AtanSeries q11EdgeS001G015082P03AtanShifted
    q11EdgeS001G015082P03AtanIndex_exact q11EdgeS001G015082P03AtanRatio_exact q11EdgeS001G015082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P03AtanSeries.lo = N3.frac (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_271ba357d42a29ca
  have hBridge5 : q11EdgeS001G015082P03AtanSeries.hi = N3.frac (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5728e757b5597f47
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G015082P03AtanSeries.lo) = N3.frac (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G015082P03AtanSeries.hi) = N3.frac (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G015082P03AtanShifted.lo = N3.frac (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f15a90b22063021d
  have hBridge17 : q11EdgeS001G015082P03AtanShifted.hi = N3.frac (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10147e69b5b72dac
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G015082P03AtanSeries.lo) = q11EdgeS001G015082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G015082P03AtanSeries.hi) = q11EdgeS001G015082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G015082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e6981dab0850e5be : q11EdgeS001G015082P03AtanPositive.lo = N3.frac (496759750116026310855654452985167568810740583401177494936633372457712399627181391268514251128894092650123916477274903256492201479488486452758170876811274052140450863161187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79650e59bd8b3084 : q11EdgeS001G015082P03AtanPositive.hi = N3.frac (496759750116324323736926264111726637242399317238203848916021433911912702598182362993007053300700607091824291442368717847048072540393642251848260152497464295682069830770451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G015082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G015082P03AtanPositive_exact : atanP q11EdgeS001G015082P03AtanMagnitude = q11EdgeS001G015082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G015082P03AtanMagnitude q11EdgeS001G015082P03AtanReduced q11EdgeS001G015082P03AtanShifted q11EdgeS001G015082P03AtanPositive
    q11EdgeS001G015082P03AtanReduced_exact q11EdgeS001G015082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P03AtanMagnitude = N3.frac (741664005963206717693) (40641485887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40641485887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40641485887499999999 rfl
  have hInt7 : (1 : Int) * 40641485887500000000 < (741664005963206717693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701022520075706717692 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G015082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G015082P03AtanShifted.lo = N3.frac (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f15a90b22063021d
  have hBridge24 : q11EdgeS001G015082P03AtanShifted.hi = N3.frac (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10147e69b5b72dac
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (940437782297095341014769984145233293194596259089105156092613176503606148055740851334344019541611928012398362793499336950800011327642976658520460518557234608693 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496759750116026310855654452985167568810740583401177494936633372457712399627181391268514251128894092650123916477274903256492201479488486452758170876811274052140450863161187423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P03AtanShifted.hi) = N3.frac (496759750116026310855654452985167568810740583401177494936633372457712399627181391268514251128894092650123916477274903256492201479488486452758170876811274052140450863161187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (940437782281470883351042233675477460263557868242923781209156189326672412584773329018314902118665715003561271327365200664617778745944648535375476776307558073803 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496759750116324323736926264111726637242399317238203848916021433911912702598182362993007053300700607091824291442368717847048072540393642251848260152497464295682069830770451361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P03AtanShifted.lo) = N3.frac (496759750116324323736926264111726637242399317238203848916021433911912702598182362993007053300700607091824291442368717847048072540393642251848260152497464295682069830770451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G015082P03AtanPositive.lo = N3.frac (496759750116026310855654452985167568810740583401177494936633372457712399627181391268514251128894092650123916477274903256492201479488486452758170876811274052140450863161187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6981dab0850e5be
  have hBridge46 : q11EdgeS001G015082P03AtanPositive.hi = N3.frac (496759750116324323736926264111726637242399317238203848916021433911912702598182362993007053300700607091824291442368717847048072540393642251848260152497464295682069830770451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79650e59bd8b3084
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (496759750116026310855654452985167568810740583401177494936633372457712399627181391268514251128894092650123916477274903256492201479488486452758170876811274052140450863161187423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496759750116026310855654452985167568810740583401177494936633372457712399627181391268514251128894092650123916477274903256492201479488486452758170876811274052140450863161187423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G015082P03AtanShifted.hi) = q11EdgeS001G015082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (496759750116324323736926264111726637242399317238203848916021433911912702598182362993007053300700607091824291442368717847048072540393642251848260152497464295682069830770451361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496759750116324323736926264111726637242399317238203848916021433911912702598182362993007053300700607091824291442368717847048072540393642251848260152497464295682069830770451361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G015082P03AtanShifted.lo) = q11EdgeS001G015082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G015082P03AtanValue_exact : atanI q11EdgeS001G015082P03AtanArgument = q11EdgeS001G015082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G015082P03AtanArgument q11EdgeS001G015082P03AtanMagnitude q11EdgeS001G015082P03AtanPositive q11EdgeS001G015082P03AtanValue
    q11EdgeS001G015082P03AtanMagnitude_exact q11EdgeS001G015082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P03AtanArgument = N3.frac (741664005963206717693) (40641485887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40641485887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40641485887499999999 rfl
  have hInt7 : (0 : Int) * 40641485887500000000 ≤ (741664005963206717693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741664005963206717693 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G015082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G015082P03AtanPositive.lo = N3.frac (496759750116026310855654452985167568810740583401177494936633372457712399627181391268514251128894092650123916477274903256492201479488486452758170876811274052140450863161187423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6981dab0850e5be
  have hBridge10 : q11EdgeS001G015082P03AtanPositive.hi = N3.frac (496759750116324323736926264111726637242399317238203848916021433911912702598182362993007053300700607091824291442368717847048072540393642251848260152497464295682069830770451361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79650e59bd8b3084
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1666918309942 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (496759750116026310855654452985167568810740583401177494936633372457712399627181391268514251128894092650123916477274903256492201479488486452758170876811274052140450863161187423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 256388010657380145185111298006731387600654898582601442591973194013665712511832046223922199795001714231047078070993136026652707678535079320627181852321806328901416527748661248 rfl
  have hInt13 : (496759750116026310855654452985167568810740583401177494936633372457712399627181391268514251128894092650123916477274903256492201479488486452758170876811274052140450863161187423 : Int) * 1099511627776 < ((1666918309942 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 71278389193023656003208990645711287536230970226309342835304271932757280508275876719893136446821291899756679010175627081369939701708048524011003759374731271098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G015082P03AtanPositive.lo) = N3.frac (1666918309942) 1099511627776 := root129_rdn_cert (1666918309942 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1666918309944 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (496759750116324323736926264111726637242399317238203848916021433911912702598182362993007053300700607091824291442368717847048072540393642251848260152497464295682069830770451361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 256390238992361220863380686461558565339745793061033259053592520064890064366554847198635571868009839240102582001049119768029948906722030654872850281080611007319828135344603135 rfl
  have hInt17 : (496759750116324323736926264111726637242399317238203848916021433911912702598182362993007053300700607091824291442368717847048072540393642251848260152497464295682069830770451361 : Int) * 1099511627776 ≤ (1666918309944 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 71276160858042580324939602190884109797140075747877526373684945881532928653553075745179764373813166890701175080119643339992698473521097189765335330615926592680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G015082P03AtanPositive.hi) = N3.frac (1666918309944) 1099511627776 := root129_rup_cert (1666918309944 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G015082P03AtanValue.lo = N3.frac (833459154971) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G015082P03AtanValue.hi = N3.frac (208364788743) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666918309942 : Int) * 549755813888 = (833459154971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G015082P03AtanPositive.lo) = q11EdgeS001G015082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666918309944 : Int) * 137438953472 = (208364788743 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G015082P03AtanPositive.hi) = q11EdgeS001G015082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G015082P03 : EV := ⟨⟨((-665442710379 : Rat) / 1099511627776), ((-166360677593 : Rat) / 274877906944)⟩, ⟨((158411132299 : Rat) / 274877906944), ((633644529199 : Rat) / 1099511627776)⟩, ⟨((833459154971 : Rat) / 549755813888), ((208364788743 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G015082P03AtU_exact : edge q11EdgeS001G015082P03U q11EdgeS001G015082Y = q11EdgeS001G015082P03 := by
  refine q11Edge082_exact q11EdgeS001G015082P03U q11EdgeS001G015082Y q11EdgeS001G015082P03LogArgument q11EdgeS001G015082P03AtanArgument q11EdgeS001G015082P03LogValue q11EdgeS001G015082P03AtanValue q11EdgeS001G015082P03
    q11EdgeS001G015082P03LogArgument_exact q11EdgeS001G015082P03AtanArgument_exact q11EdgeS001G015082P03LogValue_exact q11EdgeS001G015082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G015082P03U = N3.frac (2224992017889620153079) (1252267778780159761250) := rfl
  have hBridge5 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := rfl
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
  have hInt17 : 0 < (1252267778780159761250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252267778780159761249 rfl
  have hInt18 : (0 : Int) * 1252267778780159761250 ≤ (2224992017889620153079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2224992017889620153079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G015082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001814223024127809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001814223024127808 rfl
  have hInt22 : (0 : Int) * 1001814223024127809 ≤ (97539566130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539566130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G015082P03LogValue.lo = N3.frac (158411132299) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G015082P03LogValue.hi = N3.frac (633644529199) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (158411132299 : Int) * (274877906944 : Int) = (158411132299 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.lo) = N3.frac (158411132299) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (633644529199 : Int) * (1099511627776 : Int) = (633644529199 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.hi) = N3.frac (633644529199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G015082P03AtanValue.lo = N3.frac (833459154971) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G015082P03AtanValue.hi = N3.frac (208364788743) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((158411132299 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116466774645 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.lo) - (1 : Rat)) = N3.frac (-116466774645) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252267778780159761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (68844149192900466537266151424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2224992017889620153079 : Int) * (-116466774645 : Int) * (68844149192900466537266151424000 : Int) = (-51827528786894839770660459176391 : Int) * 1252267778780159761250 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.lo) - (1 : Rat))) = N3.frac (-51827528786894839770660459176391) (68844149192900466537266151424000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (97539566130000000 : Int) * (833459154971 : Int) * (4302759324556279158579134464 : Int) = (635119096585529474470546875 : Int) * 1001814223024127809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G015082Y * q11EdgeS001G015082P03AtanValue.lo) = N3.frac (635119096585529474470546875) (4302759324556279158579134464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (68844149192900466537266151424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4302759324556279158579134464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (68844149192900466537266151424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-51827528786894839770660459176391 : Int) * 4302759324556279158579134464 + (635119096585529474470546875 : Int) * 68844149192900466537266151424000) * (68844149192900466537266151424000 : Int) = (-41665623241526368179131709176391 : Int) * 68844149192900466537266151424000 * 4302759324556279158579134464 := rfl
  have hBridge57 : ((q11EdgeS001G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P03AtanValue.lo)) = N3.frac (-41665623241526368179131709176391) (68844149192900466537266151424000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((633644529199 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465867098577 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.hi) - (1 : Rat)) = N3.frac (-465867098577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252267778780159761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376882983858009330745323028480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2224992017889620153079 : Int) * (-465867098577 : Int) * (1376882983858009330745323028480000 : Int) = (-1036550575731221819359540323068583 : Int) * 1252267778780159761250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1036550575731221819359540323068583) (1376882983858009330745323028480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001814223024127809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075689831139069789644783616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (97539566130000000 : Int) * (208364788743 : Int) * (1075689831139069789644783616 : Int) = (158779774146572875582734375 : Int) * 1001814223024127809 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G015082Y * q11EdgeS001G015082P03AtanValue.hi) = N3.frac (158779774146572875582734375) (1075689831139069789644783616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376882983858009330745323028480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075689831139069789644783616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376882983858009330745323028480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1036550575731221819359540323068583 : Int) * 1075689831139069789644783616 + (158779774146572875582734375 : Int) * 1376882983858009330745323028480000) * (1376882983858009330745323028480000 : Int) = (-833312464823608538613640323068583 : Int) * 1376882983858009330745323028480000 * 1075689831139069789644783616 := rfl
  have hBridge77 : ((q11EdgeS001G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P03AtanValue.hi)) = N3.frac (-833312464823608538613640323068583) (1376882983858009330745323028480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (68844149192900466537266151424000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-665442710379 : Int) * 68844149192900466537266151424000 ≤ (-41665623241526368179131709176391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67737081469385901650085710659584 rfl
  have hInt80 : (-41665623241526368179131709176391 : Int) * 1099511627776 < ((-665442710379 : Int)+1) * 68844149192900466537266151424000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1107067723514564887180440764415 rfl
  have hBridge81 : (rdn ((q11EdgeS001G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P03AtanValue.lo))) = N3.frac (-665442710379) 1099511627776 := root129_rdn_cert (-665442710379 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376882983858009330745323028480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-665442710372 : Int)-1) * 1376882983858009330745323028480000 < (-833312464823608538613640323068583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 700772230195334291015652807278591 rfl
  have hInt84 : (-833312464823608538613640323068583 : Int) * 1099511627776 ≤ (-665442710372 : Int) * 1376882983858009330745323028480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 676110753662675039729670221201408 rfl
  have hBridge85 : (rup ((q11EdgeS001G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P03AtanValue.hi))) = N3.frac (-665442710372) 1099511627776 := root129_rup_cert (-665442710372 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G015082P03.g.lo = N3.frac (-665442710379) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-665442710379 : Int) * 1099511627776 = (-665442710379 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P03AtanValue.lo))) = q11EdgeS001G015082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G015082P03.g.hi = N3.frac (-166360677593) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-665442710372 : Int) * 274877906944 = (-166360677593 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G015082Y * q11EdgeS001G015082P03AtanValue.hi))) = q11EdgeS001G015082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G015082P03.l.lo = N3.frac (158411132299) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158411132299 : Int) * 274877906944 = (158411132299 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.lo) = q11EdgeS001G015082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G015082P03.l.hi = N3.frac (633644529199) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (633644529199 : Int) * 1099511627776 = (633644529199 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G015082P03LogValue.hi) = q11EdgeS001G015082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G015082P03.a.lo = N3.frac (833459154971) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (833459154971 : Int) * 549755813888 = (833459154971 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G015082P03AtanValue.lo = q11EdgeS001G015082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G015082P03.a.hi = N3.frac (208364788743) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (208364788743 : Int) * 137438953472 = (208364788743 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G015082P03AtanValue.hi = q11EdgeS001G015082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G015082P03_exact : edge (q11EdgeS001G015082X - pinnedEdge 3) q11EdgeS001G015082Y = q11EdgeS001G015082P03 := by
  rw [q11EdgeS001G015082P03U_exact]
  exact q11EdgeS001G015082P03AtU_exact

end Li2Lean.P0.Q11Data
end
