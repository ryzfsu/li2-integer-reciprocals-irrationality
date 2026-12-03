/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G002.Coordinates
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
def q11EdgeS003G002082F01U : Rat := ((19591931154451086055909 : Rat) / 5044400025523104205000)
def q11EdgeS003G002082F01LogArgument : Rat := ((385007957229979619427203024407807537473816281 : Rat) / 25445971617497494354832848259288682025000000)
def q11EdgeS003G002082F01AtanArgument : Rat := ((19591931154451086055909 : Rat) / 1078976769550000000000)
theorem q11EdgeS003G002082F01U_exact : q11EdgeS003G002082X + frequencyEdge 1 = q11EdgeS003G002082F01U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 2 + (3 : Int) * 5044400025523104205000) * (5044400025523104205000 : Int) = (19591931154451086055909 : Int) * 5044400025523104205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G002082X + frequencyEdge 1) = N3.frac (19591931154451086055909) (5044400025523104205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082F01U = N3.frac (19591931154451086055909) (5044400025523104205000) := rfl
  have hInt9 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19591931154451086055909 : Int) * 5044400025523104205000 = (19591931154451086055909 : Int) * 5044400025523104205000 := rfl
  have hBridge12 : (q11EdgeS003G002082X + frequencyEdge 1) = q11EdgeS003G002082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082F01LogArgument_exact : q11EdgeS003G002082F01U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082F01LogArgument := by
  have hBridge1 : q11EdgeS003G002082F01U = N3.frac (19591931154451086055909) (5044400025523104205000) := rfl
  have hInt2 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19591931154451086055909 : Int) * (19591931154451086055909 : Int) * (25445971617497494354832848259288682025000000 : Int) = (383843766360751065620000524407807537473816281 : Int) * 5044400025523104205000 * 5044400025523104205000 := rfl
  have hBridge6 : (q11EdgeS003G002082F01U * q11EdgeS003G002082F01U) = N3.frac (383843766360751065620000524407807537473816281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01U ^ 2) = (q11EdgeS003G002082F01U * q11EdgeS003G002082F01U) := pow_two q11EdgeS003G002082F01U
  have hBridge8 : (q11EdgeS003G002082F01U ^ 2) = N3.frac (383843766360751065620000524407807537473816281) (25445971617497494354832848259288682025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt10 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215795353910000000 : Int) * (215795353910000000 : Int) * (1017838864699899774193313930371547281 : Int) = (46567634769142152288100000000000000 : Int) * 1008880005104620841 * 1008880005104620841 := rfl
  have hBridge14 : (q11EdgeS003G002082Y * q11EdgeS003G002082Y) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G002082Y ^ 2) = (q11EdgeS003G002082Y * q11EdgeS003G002082Y) := pow_two q11EdgeS003G002082Y
  have hBridge16 : (q11EdgeS003G002082Y ^ 2) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := hBridge15.trans hBridge14
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((383843766360751065620000524407807537473816281 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 25445971617497494354832848259288682025000000) * (25445971617497494354832848259288682025000000 : Int) = (385007957229979619427203024407807537473816281 : Int) * 25445971617497494354832848259288682025000000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082F01U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (385007957229979619427203024407807537473816281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082F01LogArgument = N3.frac (385007957229979619427203024407807537473816281) (25445971617497494354832848259288682025000000) := rfl
  have hInt23 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385007957229979619427203024407807537473816281 : Int) * 25445971617497494354832848259288682025000000 = (385007957229979619427203024407807537473816281 : Int) * 25445971617497494354832848259288682025000000 := rfl
  have hBridge26 : ((q11EdgeS003G002082F01U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082F01AtanArgument_exact : q11EdgeS003G002082F01U / q11EdgeS003G002082Y = q11EdgeS003G002082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G002082F01U = N3.frac (19591931154451086055909) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19591931154451086055909 : Int) * 1008880005104620841 * (1078976769550000000000 : Int) = (19591931154451086055909 : Int) * 5044400025523104205000 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082F01U / q11EdgeS003G002082Y) = N3.frac (19591931154451086055909) (1078976769550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082F01AtanArgument = N3.frac (19591931154451086055909) (1078976769550000000000) := rfl
  have hInt10 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19591931154451086055909 : Int) * 1078976769550000000000 = (19591931154451086055909 : Int) * 1078976769550000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082F01U / q11EdgeS003G002082Y) = q11EdgeS003G002082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082F01LogK : Int := 4
def q11EdgeS003G002082F01LogDown : Rat := ((1039753787269 : Rat) / 1099511627776)
def q11EdgeS003G002082F01LogUp : Rat := ((519876893635 : Rat) / 549755813888)
def q11EdgeS003G002082F01LogY : Rat := ((-59757840507 : Rat) / 2139265415045)
theorem q11EdgeS003G002082F01LogK_exact : logRed q11EdgeS003G002082F01LogArgument = q11EdgeS003G002082F01LogK := by
  have hBridge1 : q11EdgeS003G002082F01LogArgument = N3.frac (385007957229979619427203024407807537473816281) (25445971617497494354832848259288682025000000) := rfl
  have hInt2 : (25445971617497494354832848259288682025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12582478678282227987377743064573070269169879 : Int) * 385007957229979619427203024407807537473816281 + (190378048267729564701002668438809404468276881 : Int) * 25445971617497494354832848259288682025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082F01LogArgument.num = (385007957229979619427203024407807537473816281 : Int) ∧ q11EdgeS003G002082F01LogArgument.den = (25445971617497494354832848259288682025000000 : Nat) := N3.canonical hInt2 (-12582478678282227987377743064573070269169879) (190378048267729564701002668438809404468276881) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 385007957229979619427203024407807537473816281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (385007957229979619427203024407807537473816281 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 385007957229979619427203024407807537473816281 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25445971617497494354832848259288682025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25445971617497494354832848259288682025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25445971617497494354832848259288682025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (407135545879959909677325572148618912400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (385007957229979619427203024407807537473816281 : Int) * 1 * (407135545879959909677325572148618912400000000 : Int) = (385007957229979619427203024407807537473816281 : Int) * 25445971617497494354832848259288682025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082F01LogArgument / pow2z (4 : Int)) = N3.frac (385007957229979619427203024407807537473816281) (407135545879959909677325572148618912400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (407135545879959909677325572148618912400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407135545879959909677325572148618912399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (385007957229979619427203024407807537473816281 : Int) * 3 ≤ (4 : Int) * 407135545879959909677325572148618912400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 473518311829900780427693215371053037178551157 rfl
  have hBridge42 : (q11EdgeS003G002082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (407135545879959909677325572148618912400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407135545879959909677325572148618912399999999 rfl
  have hInt45 : (2 : Int) * 407135545879959909677325572148618912400000000 ≤ (385007957229979619427203024407807537473816281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340752779930019038926957928926184787621448843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G002082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G002082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 385007957229979619427203024407807537473816281 : Int) - (Nat.log2 25445971617497494354832848259288682025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G002082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G002082F01LogDown_exact : rdn (q11EdgeS003G002082F01LogArgument / pow2z q11EdgeS003G002082F01LogK) = q11EdgeS003G002082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G002082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G002082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F01LogArgument = N3.frac (385007957229979619427203024407807537473816281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407135545879959909677325572148618912400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385007957229979619427203024407807537473816281 : Int) * 1 * (407135545879959909677325572148618912400000000 : Int) = (385007957229979619427203024407807537473816281 : Int) * 25445971617497494354832848259288682025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F01LogArgument / pow2z q11EdgeS003G002082F01LogK) = N3.frac (385007957229979619427203024407807537473816281) (407135545879959909677325572148618912400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (407135545879959909677325572148618912400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1039753787269 : Int) * 407135545879959909677325572148618912400000000 ≤ (385007957229979619427203024407807537473816281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127454006822562724789904075458111865480621056 rfl
  have hInt18 : (385007957229979619427203024407807537473816281 : Int) * 1099511627776 < ((1039753787269 : Int)+1) * 407135545879959909677325572148618912400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279681539057397184887421496690507046919378943 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082F01LogArgument / pow2z q11EdgeS003G002082F01LogK)) = N3.frac (1039753787269) 1099511627776 := root129_rdn_cert (1039753787269 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082F01LogDown = N3.frac (1039753787269) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039753787269 : Int) * 1099511627776 = (1039753787269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082F01LogArgument / pow2z q11EdgeS003G002082F01LogK)) = q11EdgeS003G002082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082F01LogUp_exact : rup (q11EdgeS003G002082F01LogArgument / pow2z q11EdgeS003G002082F01LogK) = q11EdgeS003G002082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G002082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G002082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F01LogArgument = N3.frac (385007957229979619427203024407807537473816281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407135545879959909677325572148618912400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385007957229979619427203024407807537473816281 : Int) * 1 * (407135545879959909677325572148618912400000000 : Int) = (385007957229979619427203024407807537473816281 : Int) * 25445971617497494354832848259288682025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F01LogArgument / pow2z q11EdgeS003G002082F01LogK) = N3.frac (385007957229979619427203024407807537473816281) (407135545879959909677325572148618912400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (407135545879959909677325572148618912400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1039753787270 : Int)-1) * 407135545879959909677325572148618912400000000 < (385007957229979619427203024407807537473816281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127454006822562724789904075458111865480621055 rfl
  have hInt18 : (385007957229979619427203024407807537473816281 : Int) * 1099511627776 ≤ (1039753787270 : Int) * 407135545879959909677325572148618912400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279681539057397184887421496690507046919378944 rfl
  have hBridge19 : (rup (q11EdgeS003G002082F01LogArgument / pow2z q11EdgeS003G002082F01LogK)) = N3.frac (1039753787270) 1099511627776 := root129_rup_cert (1039753787270 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082F01LogUp = N3.frac (519876893635) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1039753787270 : Int) * 549755813888 = (519876893635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082F01LogArgument / pow2z q11EdgeS003G002082F01LogK)) = q11EdgeS003G002082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082F01LogY_exact : logCoordinate q11EdgeS003G002082F01LogDown = q11EdgeS003G002082F01LogY := by
  have hBridge1 : q11EdgeS003G002082F01LogDown = N3.frac (1039753787269) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1039753787269 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-59757840507 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082F01LogDown - (1 : Rat)) = N3.frac (-59757840507) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1039753787269 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2139265415045 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082F01LogDown + (1 : Rat)) = N3.frac (2139265415045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-59757840507 : Int) * 1099511627776 * (2139265415045 : Int) = (-59757840507 : Int) * 1099511627776 * (2139265415045 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082F01LogDown - (1 : Rat)) / (q11EdgeS003G002082F01LogDown + (1 : Rat))) = N3.frac (-59757840507) (2139265415045) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082F01LogDown = ((q11EdgeS003G002082F01LogDown - (1 : Rat)) / (q11EdgeS003G002082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082F01LogDown = N3.frac (-59757840507) (2139265415045) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt23 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-59757840507 : Int) * 2139265415045 = (-59757840507 : Int) * 2139265415045 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082F01LogDown = q11EdgeS003G002082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082F01LogH0 : Rat := ((154614572523591651253802624749238766892495013449369201260762892456264150457111418668857390179232153021748529305575416141339068 : Rat) / 154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125)
def q11EdgeS003G002082F01LogH1 : Rat := ((33791811908067938083725816296910674600759316698529909028023386510947959958240500807282906216811110221 : Rat) / 101327969665013584926563213833334983705268051220101231849172363211624092836379729556584034722090234375)
def q11EdgeS003G002082F01LogH2 : Rat := ((1476899275300839667464613288332538835969410688399177969643868819541827430368 : Rat) / 7380380381676362599308688058508465152004962143091726142354611195982421203125)
def q11EdgeS003G002082F01LogH3 : Rat := ((230523405307745872784709493385228810999135400609607 : Rat) / 1612684476703987916962145059581253305892869163248125)
def q11EdgeS003G002082F01LogH4 : Rat := ((50373160671602757686025716 : Rat) / 453069195084757955122850475)
def q11EdgeS003G002082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082F01LogP1 : Rat := ((3570999502060050017049 : Rat) / 4576456516007656112352025)
def q11EdgeS003G002082F01LogP2 : Rat := ((12752037443713125165957747023743585190668401 : Rat) / 20943954242908933986521364410146146829777521600625)
def q11EdgeS003G002082F01LogP3 : Rat := ((45537519361750683064403241518911158554760866316640323395755568649 : Rat) / 95849095865926787004008935824785261714350157702489949900709236311460015625)
def q11EdgeS003G002082F01LogP4 : Rat := ((162614458965861575885186105507722280999515573072940901381794345811621808269609139896801 : Rat) / 438649219329063138210230362914870059330164723896542129217196377539498237386925236175688462000390625)
def q11EdgeS003G002082F01LogP5 : Rat := ((580696151994856123520248690486275155505850809459894647433589827208263441267313411635054940432471126150560249 : Rat) / 2007459078040162494743928685898324290747572181174456655864854581125918326690029048033647136667625949133491965504437509765625)
def q11EdgeS003G002082F01LogP6 : Rat := ((2073665669621818337480038366220333701906786545856212142285131975093105712269511625548487778562105460252051396758537370693351685201 : Rat) / 9187049178315623491013236192523750645424287106751816280289853391960544430482038699835704276475355759043505143692523610664427783290966333125244140625)
theorem q11EdgeS003G002082F01LogH6_exact : hsum (q11EdgeS003G002082F01LogY ^ 2) 6 0 = q11EdgeS003G002082F01LogH6 := by
  have hBridge1 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt2 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge6 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge8 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082F01LogH5_exact : hsum (q11EdgeS003G002082F01LogY ^ 2) 5 1 = q11EdgeS003G002082F01LogH5 := by
  have hBridge1 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt2 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge6 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge8 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3570999502060050017049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4576456516007656112352025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH6)) = q11EdgeS003G002082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F01LogY ^ 2) 5 0 q11EdgeS003G002082F01LogH6 q11EdgeS003G002082F01LogH5 q11EdgeS003G002082F01LogH6_exact hBridge32
theorem q11EdgeS003G002082F01LogH4_exact : hsum (q11EdgeS003G002082F01LogY ^ 2) 4 2 = q11EdgeS003G002082F01LogH4 := by
  have hBridge1 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt2 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge6 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge8 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F01LogH4 = N3.frac (50373160671602757686025716) (453069195084757955122850475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50341021676084217235872275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3570999502060050017049 : Int) * (1 : Int) * (50341021676084217235872275 : Int) = (3570999502060050017049 : Int) * 4576456516007656112352025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH5) = N3.frac (3570999502060050017049) (50341021676084217235872275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50341021676084217235872275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453069195084757955122850475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50341021676084217235872275 + (3570999502060050017049 : Int) * 9) * (453069195084757955122850475 : Int) = (50373160671602757686025716 : Int) * 9 * 50341021676084217235872275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH5)) = N3.frac (50373160671602757686025716) (453069195084757955122850475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453069195084757955122850475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453069195084757955122850475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50373160671602757686025716 : Int) * 453069195084757955122850475 = (50373160671602757686025716 : Int) * 453069195084757955122850475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH5)) = q11EdgeS003G002082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F01LogY ^ 2) 4 1 q11EdgeS003G002082F01LogH5 q11EdgeS003G002082F01LogH4 q11EdgeS003G002082F01LogH5_exact hBridge32
theorem q11EdgeS003G002082F01LogH3_exact : hsum (q11EdgeS003G002082F01LogY ^ 2) 3 3 = q11EdgeS003G002082F01LogH3 := by
  have hBridge1 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt2 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge6 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge8 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F01LogH3 = N3.frac (230523405307745872784709493385228810999135400609607) (1612684476703987916962145059581253305892869163248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F01LogH4 = N3.frac (50373160671602757686025716) (453069195084757955122850475) := rfl
  have hInt19 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (453069195084757955122850475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (230383496671998273851735008511607615127552737606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3570999502060050017049 : Int) * (50373160671602757686025716 : Int) * (230383496671998273851735008511607615127552737606875 : Int) = (19986947963942704710640696231599410226094714676 : Int) * 4576456516007656112352025 * 453069195084757955122850475 := rfl
  have hBridge23 : ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH4) = N3.frac (19986947963942704710640696231599410226094714676) (230383496671998273851735008511607615127552737606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230383496671998273851735008511607615127552737606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1612684476703987916962145059581253305892869163248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 230383496671998273851735008511607615127552737606875 + (19986947963942704710640696231599410226094714676 : Int) * 7) * (1612684476703987916962145059581253305892869163248125 : Int) = (230523405307745872784709493385228810999135400609607 : Int) * 7 * 230383496671998273851735008511607615127552737606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH4)) = N3.frac (230523405307745872784709493385228810999135400609607) (1612684476703987916962145059581253305892869163248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1612684476703987916962145059581253305892869163248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1612684476703987916962145059581253305892869163248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230523405307745872784709493385228810999135400609607 : Int) * 1612684476703987916962145059581253305892869163248125 = (230523405307745872784709493385228810999135400609607 : Int) * 1612684476703987916962145059581253305892869163248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH4)) = q11EdgeS003G002082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F01LogY ^ 2) 3 2 q11EdgeS003G002082F01LogH4 q11EdgeS003G002082F01LogH3 q11EdgeS003G002082F01LogH4_exact hBridge32
theorem q11EdgeS003G002082F01LogH2_exact : hsum (q11EdgeS003G002082F01LogY ^ 2) 2 4 = q11EdgeS003G002082F01LogH2 := by
  have hBridge1 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt2 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge6 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge8 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F01LogH2 = N3.frac (1476899275300839667464613288332538835969410688399177969643868819541827430368) (7380380381676362599308688058508465152004962143091726142354611195982421203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F01LogH3 = N3.frac (230523405307745872784709493385228810999135400609607) (1612684476703987916962145059581253305892869163248125) := rfl
  have hInt19 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1612684476703987916962145059581253305892869163248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7380380381676362599308688058508465152004962143091726142354611195982421203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3570999502060050017049 : Int) * (230523405307745872784709493385228810999135400609607 : Int) * (7380380381676362599308688058508465152004962143091726142354611195982421203125 : Int) = (823198965567147602875676630845805568418259780832741172946580345343189743 : Int) * 4576456516007656112352025 * 1612684476703987916962145059581253305892869163248125 := rfl
  have hBridge23 : ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH3) = N3.frac (823198965567147602875676630845805568418259780832741172946580345343189743) (7380380381676362599308688058508465152004962143091726142354611195982421203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7380380381676362599308688058508465152004962143091726142354611195982421203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7380380381676362599308688058508465152004962143091726142354611195982421203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7380380381676362599308688058508465152004962143091726142354611195982421203125 + (823198965567147602875676630845805568418259780832741172946580345343189743 : Int) * 5) * (7380380381676362599308688058508465152004962143091726142354611195982421203125 : Int) = (1476899275300839667464613288332538835969410688399177969643868819541827430368 : Int) * 5 * 7380380381676362599308688058508465152004962143091726142354611195982421203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH3)) = N3.frac (1476899275300839667464613288332538835969410688399177969643868819541827430368) (7380380381676362599308688058508465152004962143091726142354611195982421203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7380380381676362599308688058508465152004962143091726142354611195982421203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7380380381676362599308688058508465152004962143091726142354611195982421203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1476899275300839667464613288332538835969410688399177969643868819541827430368 : Int) * 7380380381676362599308688058508465152004962143091726142354611195982421203125 = (1476899275300839667464613288332538835969410688399177969643868819541827430368 : Int) * 7380380381676362599308688058508465152004962143091726142354611195982421203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH3)) = q11EdgeS003G002082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F01LogY ^ 2) 2 3 q11EdgeS003G002082F01LogH3 q11EdgeS003G002082F01LogH2 q11EdgeS003G002082F01LogH3_exact hBridge32
theorem q11EdgeS003G002082F01LogH1_exact : hsum (q11EdgeS003G002082F01LogY ^ 2) 1 5 = q11EdgeS003G002082F01LogH1 := by
  have hBridge1 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt2 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge6 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge8 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F01LogH1 = N3.frac (33791811908067938083725816296910674600759316698529909028023386510947959958240500807282906216811110221) (101327969665013584926563213833334983705268051220101231849172363211624092836379729556584034722090234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F01LogH2 = N3.frac (1476899275300839667464613288332538835969410688399177969643868819541827430368) (7380380381676362599308688058508465152004962143091726142354611195982421203125) := rfl
  have hInt19 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7380380381676362599308688058508465152004962143091726142354611195982421203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33775989888337861642187737944444994568422683740033743949724121070541364278793243185528011574030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3570999502060050017049 : Int) * (1476899275300839667464613288332538835969410688399177969643868819541827430368 : Int) * (33775989888337861642187737944444994568422683740033743949724121070541364278793243185528011574030078125 : Int) = (5274006576692147179359450821893344112210986165388359433088480135531893149085873918298214260344032 : Int) * 4576456516007656112352025 * 7380380381676362599308688058508465152004962143091726142354611195982421203125 := rfl
  have hBridge23 : ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH2) = N3.frac (5274006576692147179359450821893344112210986165388359433088480135531893149085873918298214260344032) (33775989888337861642187737944444994568422683740033743949724121070541364278793243185528011574030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33775989888337861642187737944444994568422683740033743949724121070541364278793243185528011574030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101327969665013584926563213833334983705268051220101231849172363211624092836379729556584034722090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33775989888337861642187737944444994568422683740033743949724121070541364278793243185528011574030078125 + (5274006576692147179359450821893344112210986165388359433088480135531893149085873918298214260344032 : Int) * 3) * (101327969665013584926563213833334983705268051220101231849172363211624092836379729556584034722090234375 : Int) = (33791811908067938083725816296910674600759316698529909028023386510947959958240500807282906216811110221 : Int) * 3 * 33775989888337861642187737944444994568422683740033743949724121070541364278793243185528011574030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH2)) = N3.frac (33791811908067938083725816296910674600759316698529909028023386510947959958240500807282906216811110221) (101327969665013584926563213833334983705268051220101231849172363211624092836379729556584034722090234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101327969665013584926563213833334983705268051220101231849172363211624092836379729556584034722090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101327969665013584926563213833334983705268051220101231849172363211624092836379729556584034722090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33791811908067938083725816296910674600759316698529909028023386510947959958240500807282906216811110221 : Int) * 101327969665013584926563213833334983705268051220101231849172363211624092836379729556584034722090234375 = (33791811908067938083725816296910674600759316698529909028023386510947959958240500807282906216811110221 : Int) * 101327969665013584926563213833334983705268051220101231849172363211624092836379729556584034722090234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH2)) = q11EdgeS003G002082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F01LogY ^ 2) 1 4 q11EdgeS003G002082F01LogH2 q11EdgeS003G002082F01LogH1 q11EdgeS003G002082F01LogH2_exact hBridge32
theorem q11EdgeS003G002082F01LogH0_exact : hsum (q11EdgeS003G002082F01LogY ^ 2) 0 6 = q11EdgeS003G002082F01LogH0 := by
  have hBridge1 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt2 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge6 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge8 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082F01LogH0 = N3.frac (154614572523591651253802624749238766892495013449369201260762892456264150457111418668857390179232153021748529305575416141339068) (154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082F01LogH1 = N3.frac (33791811908067938083725816296910674600759316698529909028023386510947959958240500807282906216811110221) (101327969665013584926563213833334983705268051220101231849172363211624092836379729556584034722090234375) := rfl
  have hInt19 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101327969665013584926563213833334983705268051220101231849172363211624092836379729556584034722090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3570999502060050017049 : Int) * (33791811908067938083725816296910674600759316698529909028023386510947959958240500807282906216811110221 : Int) * (154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 : Int) = (40223514499139158520115935067796504931955498936038759169089709568439301979181970266560655824954938469647961733727889385943 : Int) * 4576456516007656112352025 * 101327969665013584926563213833334983705268051220101231849172363211624092836379729556584034722090234375 := rfl
  have hBridge23 : ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH1) = N3.frac (40223514499139158520115935067796504931955498936038759169089709568439301979181970266560655824954938469647961733727889385943) (154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 + (40223514499139158520115935067796504931955498936038759169089709568439301979181970266560655824954938469647961733727889385943 : Int) * 1) * (154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 : Int) = (154614572523591651253802624749238766892495013449369201260762892456264150457111418668857390179232153021748529305575416141339068 : Int) * 1 * 154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH1)) = N3.frac (154614572523591651253802624749238766892495013449369201260762892456264150457111418668857390179232153021748529305575416141339068) (154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154614572523591651253802624749238766892495013449369201260762892456264150457111418668857390179232153021748529305575416141339068 : Int) * 154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 = (154614572523591651253802624749238766892495013449369201260762892456264150457111418668857390179232153021748529305575416141339068 : Int) * 154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082F01LogY ^ 2) * q11EdgeS003G002082F01LogH1)) = q11EdgeS003G002082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082F01LogY ^ 2) 0 5 q11EdgeS003G002082F01LogH1 q11EdgeS003G002082F01LogH0 q11EdgeS003G002082F01LogH1_exact hBridge32
theorem q11EdgeS003G002082F01LogP0_exact : (q11EdgeS003G002082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082F01LogP0 := by
  have hBridge1 : q11EdgeS003G002082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082F01LogP1_exact : (q11EdgeS003G002082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082F01LogP1 := by
  have hBridge1 : q11EdgeS003G002082F01LogP1 = N3.frac (3570999502060050017049) (4576456516007656112352025) := rfl
  have hBridge2 : q11EdgeS003G002082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt4 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge8 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge10 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3570999502060050017049 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 1 * 4576456516007656112352025 := rfl
  have hBridge15 : (q11EdgeS003G002082F01LogP0 * (q11EdgeS003G002082F01LogY ^ 2)) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3570999502060050017049 : Int) * 4576456516007656112352025 = (3570999502060050017049 : Int) * 4576456516007656112352025 := rfl
  have hBridge19 : (q11EdgeS003G002082F01LogP0 * (q11EdgeS003G002082F01LogY ^ 2)) = q11EdgeS003G002082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F01LogY ^ 2) 0 q11EdgeS003G002082F01LogP0 q11EdgeS003G002082F01LogP1 q11EdgeS003G002082F01LogP0_exact hBridge19
theorem q11EdgeS003G002082F01LogP2_exact : (q11EdgeS003G002082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082F01LogP2 := by
  have hBridge1 : q11EdgeS003G002082F01LogP2 = N3.frac (12752037443713125165957747023743585190668401) (20943954242908933986521364410146146829777521600625) := rfl
  have hBridge2 : q11EdgeS003G002082F01LogP1 = N3.frac (3570999502060050017049) (4576456516007656112352025) := rfl
  have hBridge3 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt4 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge8 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge10 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge9.trans hBridge8
  have hInt11 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20943954242908933986521364410146146829777521600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3570999502060050017049 : Int) * (3570999502060050017049 : Int) * (20943954242908933986521364410146146829777521600625 : Int) = (12752037443713125165957747023743585190668401 : Int) * 4576456516007656112352025 * 4576456516007656112352025 := rfl
  have hBridge15 : (q11EdgeS003G002082F01LogP1 * (q11EdgeS003G002082F01LogY ^ 2)) = N3.frac (12752037443713125165957747023743585190668401) (20943954242908933986521364410146146829777521600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20943954242908933986521364410146146829777521600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20943954242908933986521364410146146829777521600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12752037443713125165957747023743585190668401 : Int) * 20943954242908933986521364410146146829777521600625 = (12752037443713125165957747023743585190668401 : Int) * 20943954242908933986521364410146146829777521600625 := rfl
  have hBridge19 : (q11EdgeS003G002082F01LogP1 * (q11EdgeS003G002082F01LogY ^ 2)) = q11EdgeS003G002082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F01LogY ^ 2) 1 q11EdgeS003G002082F01LogP1 q11EdgeS003G002082F01LogP2 q11EdgeS003G002082F01LogP1_exact hBridge19
theorem q11EdgeS003G002082F01LogP3_exact : (q11EdgeS003G002082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082F01LogP3 := by
  have hBridge1 : q11EdgeS003G002082F01LogP3 = N3.frac (45537519361750683064403241518911158554760866316640323395755568649) (95849095865926787004008935824785261714350157702489949900709236311460015625) := rfl
  have hBridge2 : q11EdgeS003G002082F01LogP2 = N3.frac (12752037443713125165957747023743585190668401) (20943954242908933986521364410146146829777521600625) := rfl
  have hBridge3 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt4 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge8 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge10 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge9.trans hBridge8
  have hInt11 : (20943954242908933986521364410146146829777521600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95849095865926787004008935824785261714350157702489949900709236311460015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12752037443713125165957747023743585190668401 : Int) * (3570999502060050017049 : Int) * (95849095865926787004008935824785261714350157702489949900709236311460015625 : Int) = (45537519361750683064403241518911158554760866316640323395755568649 : Int) * 20943954242908933986521364410146146829777521600625 * 4576456516007656112352025 := rfl
  have hBridge15 : (q11EdgeS003G002082F01LogP2 * (q11EdgeS003G002082F01LogY ^ 2)) = N3.frac (45537519361750683064403241518911158554760866316640323395755568649) (95849095865926787004008935824785261714350157702489949900709236311460015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95849095865926787004008935824785261714350157702489949900709236311460015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95849095865926787004008935824785261714350157702489949900709236311460015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45537519361750683064403241518911158554760866316640323395755568649 : Int) * 95849095865926787004008935824785261714350157702489949900709236311460015625 = (45537519361750683064403241518911158554760866316640323395755568649 : Int) * 95849095865926787004008935824785261714350157702489949900709236311460015625 := rfl
  have hBridge19 : (q11EdgeS003G002082F01LogP2 * (q11EdgeS003G002082F01LogY ^ 2)) = q11EdgeS003G002082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F01LogY ^ 2) 2 q11EdgeS003G002082F01LogP2 q11EdgeS003G002082F01LogP3 q11EdgeS003G002082F01LogP2_exact hBridge19
theorem q11EdgeS003G002082F01LogP4_exact : (q11EdgeS003G002082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082F01LogP4 := by
  have hBridge1 : q11EdgeS003G002082F01LogP4 = N3.frac (162614458965861575885186105507722280999515573072940901381794345811621808269609139896801) (438649219329063138210230362914870059330164723896542129217196377539498237386925236175688462000390625) := rfl
  have hBridge2 : q11EdgeS003G002082F01LogP3 = N3.frac (45537519361750683064403241518911158554760866316640323395755568649) (95849095865926787004008935824785261714350157702489949900709236311460015625) := rfl
  have hBridge3 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt4 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge8 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge10 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge9.trans hBridge8
  have hInt11 : (95849095865926787004008935824785261714350157702489949900709236311460015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (438649219329063138210230362914870059330164723896542129217196377539498237386925236175688462000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45537519361750683064403241518911158554760866316640323395755568649 : Int) * (3570999502060050017049 : Int) * (438649219329063138210230362914870059330164723896542129217196377539498237386925236175688462000390625 : Int) = (162614458965861575885186105507722280999515573072940901381794345811621808269609139896801 : Int) * 95849095865926787004008935824785261714350157702489949900709236311460015625 * 4576456516007656112352025 := rfl
  have hBridge15 : (q11EdgeS003G002082F01LogP3 * (q11EdgeS003G002082F01LogY ^ 2)) = N3.frac (162614458965861575885186105507722280999515573072940901381794345811621808269609139896801) (438649219329063138210230362914870059330164723896542129217196377539498237386925236175688462000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (438649219329063138210230362914870059330164723896542129217196377539498237386925236175688462000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (438649219329063138210230362914870059330164723896542129217196377539498237386925236175688462000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162614458965861575885186105507722280999515573072940901381794345811621808269609139896801 : Int) * 438649219329063138210230362914870059330164723896542129217196377539498237386925236175688462000390625 = (162614458965861575885186105507722280999515573072940901381794345811621808269609139896801 : Int) * 438649219329063138210230362914870059330164723896542129217196377539498237386925236175688462000390625 := rfl
  have hBridge19 : (q11EdgeS003G002082F01LogP3 * (q11EdgeS003G002082F01LogY ^ 2)) = q11EdgeS003G002082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F01LogY ^ 2) 3 q11EdgeS003G002082F01LogP3 q11EdgeS003G002082F01LogP4 q11EdgeS003G002082F01LogP3_exact hBridge19
theorem q11EdgeS003G002082F01LogP5_exact : (q11EdgeS003G002082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082F01LogP5 := by
  have hBridge1 : q11EdgeS003G002082F01LogP5 = N3.frac (580696151994856123520248690486275155505850809459894647433589827208263441267313411635054940432471126150560249) (2007459078040162494743928685898324290747572181174456655864854581125918326690029048033647136667625949133491965504437509765625) := rfl
  have hBridge2 : q11EdgeS003G002082F01LogP4 = N3.frac (162614458965861575885186105507722280999515573072940901381794345811621808269609139896801) (438649219329063138210230362914870059330164723896542129217196377539498237386925236175688462000390625) := rfl
  have hBridge3 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt4 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge8 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge10 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge9.trans hBridge8
  have hInt11 : (438649219329063138210230362914870059330164723896542129217196377539498237386925236175688462000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2007459078040162494743928685898324290747572181174456655864854581125918326690029048033647136667625949133491965504437509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162614458965861575885186105507722280999515573072940901381794345811621808269609139896801 : Int) * (3570999502060050017049 : Int) * (2007459078040162494743928685898324290747572181174456655864854581125918326690029048033647136667625949133491965504437509765625 : Int) = (580696151994856123520248690486275155505850809459894647433589827208263441267313411635054940432471126150560249 : Int) * 438649219329063138210230362914870059330164723896542129217196377539498237386925236175688462000390625 * 4576456516007656112352025 := rfl
  have hBridge15 : (q11EdgeS003G002082F01LogP4 * (q11EdgeS003G002082F01LogY ^ 2)) = N3.frac (580696151994856123520248690486275155505850809459894647433589827208263441267313411635054940432471126150560249) (2007459078040162494743928685898324290747572181174456655864854581125918326690029048033647136667625949133491965504437509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2007459078040162494743928685898324290747572181174456655864854581125918326690029048033647136667625949133491965504437509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2007459078040162494743928685898324290747572181174456655864854581125918326690029048033647136667625949133491965504437509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (580696151994856123520248690486275155505850809459894647433589827208263441267313411635054940432471126150560249 : Int) * 2007459078040162494743928685898324290747572181174456655864854581125918326690029048033647136667625949133491965504437509765625 = (580696151994856123520248690486275155505850809459894647433589827208263441267313411635054940432471126150560249 : Int) * 2007459078040162494743928685898324290747572181174456655864854581125918326690029048033647136667625949133491965504437509765625 := rfl
  have hBridge19 : (q11EdgeS003G002082F01LogP4 * (q11EdgeS003G002082F01LogY ^ 2)) = q11EdgeS003G002082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F01LogY ^ 2) 4 q11EdgeS003G002082F01LogP4 q11EdgeS003G002082F01LogP5 q11EdgeS003G002082F01LogP4_exact hBridge19
theorem q11EdgeS003G002082F01LogP6_exact : (q11EdgeS003G002082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082F01LogP6 := by
  have hBridge1 : q11EdgeS003G002082F01LogP6 = N3.frac (2073665669621818337480038366220333701906786545856212142285131975093105712269511625548487778562105460252051396758537370693351685201) (9187049178315623491013236192523750645424287106751816280289853391960544430482038699835704276475355759043505143692523610664427783290966333125244140625) := rfl
  have hBridge2 : q11EdgeS003G002082F01LogP5 = N3.frac (580696151994856123520248690486275155505850809459894647433589827208263441267313411635054940432471126150560249) (2007459078040162494743928685898324290747572181174456655864854581125918326690029048033647136667625949133491965504437509765625) := rfl
  have hBridge3 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hInt4 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge8 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge10 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge9.trans hBridge8
  have hInt11 : (2007459078040162494743928685898324290747572181174456655864854581125918326690029048033647136667625949133491965504437509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9187049178315623491013236192523750645424287106751816280289853391960544430482038699835704276475355759043505143692523610664427783290966333125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (580696151994856123520248690486275155505850809459894647433589827208263441267313411635054940432471126150560249 : Int) * (3570999502060050017049 : Int) * (9187049178315623491013236192523750645424287106751816280289853391960544430482038699835704276475355759043505143692523610664427783290966333125244140625 : Int) = (2073665669621818337480038366220333701906786545856212142285131975093105712269511625548487778562105460252051396758537370693351685201 : Int) * 2007459078040162494743928685898324290747572181174456655864854581125918326690029048033647136667625949133491965504437509765625 * 4576456516007656112352025 := rfl
  have hBridge15 : (q11EdgeS003G002082F01LogP5 * (q11EdgeS003G002082F01LogY ^ 2)) = N3.frac (2073665669621818337480038366220333701906786545856212142285131975093105712269511625548487778562105460252051396758537370693351685201) (9187049178315623491013236192523750645424287106751816280289853391960544430482038699835704276475355759043505143692523610664427783290966333125244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9187049178315623491013236192523750645424287106751816280289853391960544430482038699835704276475355759043505143692523610664427783290966333125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9187049178315623491013236192523750645424287106751816280289853391960544430482038699835704276475355759043505143692523610664427783290966333125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2073665669621818337480038366220333701906786545856212142285131975093105712269511625548487778562105460252051396758537370693351685201 : Int) * 9187049178315623491013236192523750645424287106751816280289853391960544430482038699835704276475355759043505143692523610664427783290966333125244140625 = (2073665669621818337480038366220333701906786545856212142285131975093105712269511625548487778562105460252051396758537370693351685201 : Int) * 9187049178315623491013236192523750645424287106751816280289853391960544430482038699835704276475355759043505143692523610664427783290966333125244140625 := rfl
  have hBridge19 : (q11EdgeS003G002082F01LogP5 * (q11EdgeS003G002082F01LogY ^ 2)) = q11EdgeS003G002082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F01LogY ^ 2) 5 q11EdgeS003G002082F01LogP5 q11EdgeS003G002082F01LogP6 q11EdgeS003G002082F01LogP5_exact hBridge19
def q11EdgeS003G002082F01LogPositive : QI := ⟨((1493525224825 : Rat) / 549755813888), ((746762612413 : Rat) / 274877906944)⟩
theorem q11EdgeS003G002082F01LogPositive_exact : logPos q11EdgeS003G002082F01LogArgument q11EdgeS003G002082F01LogK = q11EdgeS003G002082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082F01LogArgument q11EdgeS003G002082F01LogK q11EdgeS003G002082F01LogDown q11EdgeS003G002082F01LogUp q11EdgeS003G002082F01LogY q11EdgeS003G002082F01LogH0 q11EdgeS003G002082F01LogP6 q11EdgeS003G002082F01LogPositive
    q11EdgeS003G002082F01LogDown_exact q11EdgeS003G002082F01LogUp_exact q11EdgeS003G002082F01LogY_exact q11EdgeS003G002082F01LogH0_exact q11EdgeS003G002082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F01LogDown = N3.frac (1039753787269) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082F01LogUp = N3.frac (519876893635) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G002082F01LogY = N3.frac (-59757840507) (2139265415045) := rfl
  have hBridge7 : q11EdgeS003G002082F01LogH0 = N3.frac (154614572523591651253802624749238766892495013449369201260762892456264150457111418668857390179232153021748529305575416141339068) (154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125) := rfl
  have hBridge8 : q11EdgeS003G002082F01LogP6 = N3.frac (2073665669621818337480038366220333701906786545856212142285131975093105712269511625548487778562105460252051396758537370693351685201) (9187049178315623491013236192523750645424287106751816280289853391960544430482038699835704276475355759043505143692523610664427783290966333125244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1039753787269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039753787268 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2139265415045 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139265415044 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-59757840507 : Int) * 1 < (0 : Int) * 2139265415045 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59757840506 rfl
  have hBridge16 : q11EdgeS003G002082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G002082F01LogY) = N3.frac (59757840507) (2139265415045) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-59757840507) (2139265415045))
  have hInt18 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-59757840507 : Int) * (154614572523591651253802624749238766892495013449369201260762892456264150457111418668857390179232153021748529305575416141339068 : Int) * (330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625 : Int) = (-9239432964922774390421503827022981101623069029000224648698652244545426576077915300742082170258823143999866716504391183634293394952027476 : Int) * 2139265415045 * 154574349009092512095282508814170970387563057950433162501593802746695711155132236698590829523407198083278881343841688251953125 := rfl
  have hBridge22 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogH0) = N3.frac (-9239432964922774390421503827022981101623069029000224648698652244545426576077915300742082170258823143999866716504391183634293394952027476) (330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9239432964922774390421503827022981101623069029000224648698652244545426576077915300742082170258823143999866716504391183634293394952027476 : Int) * (330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625 : Int) = (-18478865929845548780843007654045962203246138058000449297397304489090853152155830601484164340517646287999733433008782367268586789904054952 : Int) * 1 * 330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogH0)) = N3.frac (-18478865929845548780843007654045962203246138058000449297397304489090853152155830601484164340517646287999733433008782367268586789904054952) (330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9187049178315623491013236192523750645424287106751816280289853391960544430482038699835704276475355759043505143692523610664427783290966333125244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19653536573488198501510382550987936950503674187548666476661861269454675147339321668621780082323933367584235043432978885831499090039378408632297138461094970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59757840507 : Int) * (2073665669621818337480038366220333701906786545856212142285131975093105712269511625548487778562105460252051396758537370693351685201 : Int) * (19653536573488198501510382550987936950503674187548666476661861269454675147339321668621780082323933367584235043432978885831499090039378408632297138461094970703125 : Int) = (123917782350101975218460032984835557778862632188168966953831707085059707629092108718308839066353031887855915387063252988492446009501030236907 : Int) * 2139265415045 * 9187049178315623491013236192523750645424287106751816280289853391960544430482038699835704276475355759043505143692523610664427783290966333125244140625 := rfl
  have hBridge32 : ((-q11EdgeS003G002082F01LogY) * q11EdgeS003G002082F01LogP6) = N3.frac (123917782350101975218460032984835557778862632188168966953831707085059707629092108718308839066353031887855915387063252988492446009501030236907) (19653536573488198501510382550987936950503674187548666476661861269454675147339321668621780082323933367584235043432978885831499090039378408632297138461094970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2139265415045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-59757840507 : Int) * (-59757840507 : Int) * (4576456516007656112352025 : Int) = (3570999502060050017049 : Int) * 2139265415045 * 2139265415045 := rfl
  have hBridge37 : (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) = N3.frac (3570999502060050017049) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G002082F01LogY ^ 2) = (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogY) := pow_two q11EdgeS003G002082F01LogY
  have hBridge39 : (q11EdgeS003G002082F01LogY ^ 2) = N3.frac (3570999502060050017049) (4576456516007656112352025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4576456516007656112352025 - (3570999502060050017049 : Int) * 1) * (4576456516007656112352025 : Int) = (4572885516505596062334976 : Int) * 1 * 4576456516007656112352025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G002082F01LogY ^ 2)) = N3.frac (4572885516505596062334976) (4576456516007656112352025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19653536573488198501510382550987936950503674187548666476661861269454675147339321668621780082323933367584235043432978885831499090039378408632297138461094970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4576456516007656112352025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19638200959772180856019771546787894009959699614582912223029125036528891085176988766983046856087681994172728204117343272984734226988116104283780074700800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4572885516505596062334976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (123917782350101975218460032984835557778862632188168966953831707085059707629092108718308839066353031887855915387063252988492446009501030236907 : Int) * 4576456516007656112352025 * (19638200959772180856019771546787894009959699614582912223029125036528891085176988766983046856087681994172728204117343272984734226988116104283780074700800000000000 : Int) = (123917782350101975218460032984835557778862632188168966953831707085059707629092108718308839066353031887855915387063252988492446009501030236907 : Int) * 19653536573488198501510382550987936950503674187548666476661861269454675147339321668621780082323933367584235043432978885831499090039378408632297138461094970703125 * (4572885516505596062334976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G002082F01LogY) * q11EdgeS003G002082F01LogP6) / ((1 : Rat) - (q11EdgeS003G002082F01LogY ^ 2))) = N3.frac (123917782350101975218460032984835557778862632188168966953831707085059707629092108718308839066353031887855915387063252988492446009501030236907) (19638200959772180856019771546787894009959699614582912223029125036528891085176988766983046856087681994172728204117343272984734226988116104283780074700800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19638200959772180856019771546787894009959699614582912223029125036528891085176988766983046856087681994172728204117343272984734226988116104283780074700800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9819100479886090428009885773393947004979849807291456111514562518264445542588494383491523428043840997086364102058671636492367113494058052141890037350400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (123917782350101975218460032984835557778862632188168966953831707085059707629092108718308839066353031887855915387063252988492446009501030236907 : Int) * (9819100479886090428009885773393947004979849807291456111514562518264445542588494383491523428043840997086364102058671636492367113494058052141890037350400000000000 : Int) = (123917782350101975218460032984835557778862632188168966953831707085059707629092108718308839066353031887855915387063252988492446009501030236907 : Int) * 1 * 19638200959772180856019771546787894009959699614582912223029125036528891085176988766983046856087681994172728204117343272984734226988116104283780074700800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G002082F01LogY) * q11EdgeS003G002082F01LogP6) / ((1 : Rat) - (q11EdgeS003G002082F01LogY ^ 2)))) = N3.frac (123917782350101975218460032984835557778862632188168966953831707085059707629092108718308839066353031887855915387063252988492446009501030236907) (9819100479886090428009885773393947004979849807291456111514562518264445542588494383491523428043840997086364102058671636492367113494058052141890037350400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G002082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G002082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G002082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G002082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((519876893635 : Int) * 1099511627776 - (1039753787269 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G002082F01LogUp - q11EdgeS003G002082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1039753787269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1039753787269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1039753787269 : Int) = (1 : Int) * 1099511627776 * (1039753787269 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G002082F01LogUp - q11EdgeS003G002082F01LogDown) / q11EdgeS003G002082F01LogDown) = N3.frac (1) (1039753787269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9819100479886090428009885773393947004979849807291456111514562518264445542588494383491523428043840997086364102058671636492367113494058052141890037350400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (151214147390245792591352240910266783876689687032288424117324262781272461355862813505769460791875151355130007171703543201982453547808494002985106575196160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18478865929845548780843007654045962203246138058000449297397304489090853152155830601484164340517646287999733433008782367268586789904054952 : Int) * 9819100479886090428009885773393947004979849807291456111514562518264445542588494383491523428043840997086364102058671636492367113494058052141890037350400000000000 - (123917782350101975218460032984835557778862632188168966953831707085059707629092108718308839066353031887855915387063252988492446009501030236907 : Int) * 330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625) * (151214147390245792591352240910266783876689687032288424117324262781272461355862813505769460791875151355130007171703543201982453547808494002985106575196160000000000 : Int) = (-8450173837203942400661764077851869179968372217691508966533328865369486580141064160606367057894305775291401528273600626255650386571051393943558558756085839208483 : Int) * 330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625 * 9819100479886090428009885773393947004979849807291456111514562518264445542588494383491523428043840997086364102058671636492367113494058052141890037350400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082F01LogY) * q11EdgeS003G002082F01LogP6) / ((1 : Rat) - (q11EdgeS003G002082F01LogY ^ 2))))) = N3.frac (-8450173837203942400661764077851869179968372217691508966533328865369486580141064160606367057894305775291401528273600626255650386571051393943558558756085839208483) (151214147390245792591352240910266783876689687032288424117324262781272461355862813505769460791875151355130007171703543201982453547808494002985106575196160000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G002082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (151214147390245792591352240910266783876689687032288424117324262781272461355862813505769460791875151355130007171703543201982453547808494002985106575196160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7383503290539345341374621138196620306478988624623458208853723768616819402141738940711399452728278874762207381430837070409299489639086621239507156992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8450173837203942400661764077851869179968372217691508966533328865369486580141064160606367057894305775291401528273600626255650386571051393943558558756085839208483 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 151214147390245792591352240910266783876689687032288424117324262781272461355862813505769460791875151355130007171703543201982453547808494002985106575196160000000000) * (7383503290539345341374621138196620306478988624623458208853723768616819402141738940711399452728278874762207381430837070409299489639086621239507156992000000000000000000000 : Int) = (20058811809574979998057476666878168705418064702527516886898750739851181872777547846704726986138183372623920720226497133968625983345894888547383816732410002718284030990281 : Int) * 151214147390245792591352240910266783876689687032288424117324262781272461355862813505769460791875151355130007171703543201982453547808494002985106575196160000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082F01LogY) * q11EdgeS003G002082F01LogP6) / ((1 : Rat) - (q11EdgeS003G002082F01LogY ^ 2))))) + ((q11EdgeS003G002082F01LogK : Rat) * L2.lo)) = N3.frac (20058811809574979998057476666878168705418064702527516886898750739851181872777547846704726986138183372623920720226497133968625983345894888547383816732410002718284030990281) (7383503290539345341374621138196620306478988624623458208853723768616819402141738940711399452728278874762207381430837070409299489639086621239507156992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9819100479886090428009885773393947004979849807291456111514562518264445542588494383491523428043840997086364102058671636492367113494058052141890037350400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (756070736951228962956761204551333919383448435161442120586621313906362306779314067528847303959375756775650035858517716009912267739042470014925532875980800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18478865929845548780843007654045962203246138058000449297397304489090853152155830601484164340517646287999733433008782367268586789904054952 : Int) * 9819100479886090428009885773393947004979849807291456111514562518264445542588494383491523428043840997086364102058671636492367113494058052141890037350400000000000 + (123917782350101975218460032984835557778862632188168966953831707085059707629092108718308839066353031887855915387063252988492446009501030236907 : Int) * 330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625) * (756070736951228962956761204551333919383448435161442120586621313906362306779314067528847303959375756775650035858517716009912267739042470014925532875980800000000000 : Int) = (-42250869186019711984225481907343641716199016008792868934721798969869411989815237911932640314591344133837446425149636220548440963247516009489956108317270539558737 : Int) * 330675558888246977366316218804876331743740489672442786416503996906909861526605400722870091487022539150166124572516796573088002485009765625 * 9819100479886090428009885773393947004979849807291456111514562518264445542588494383491523428043840997086364102058671636492367113494058052141890037350400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F01LogY) * q11EdgeS003G002082F01LogP6) / ((1 : Rat) - (q11EdgeS003G002082F01LogY ^ 2))))) = N3.frac (-42250869186019711984225481907343641716199016008792868934721798969869411989815237911932640314591344133837446425149636220548440963247516009489956108317270539558737) (756070736951228962956761204551333919383448435161442120586621313906362306779314067528847303959375756775650035858517716009912267739042470014925532875980800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (756070736951228962956761204551333919383448435161442120586621313906362306779314067528847303959375756775650035858517716009912267739042470014925532875980800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1039753787269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (756070736951228962956761204551333919383448435161442120586621313906362306779314067528847303959375756775650035858517716009912267739042470014925532875980800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42250869186019711984225481907343641716199016008792868934721798969869411989815237911932640314591344133837446425149636220548440963247516009489956108317270539558737 : Int) * 1039753787269 + (1 : Int) * 756070736951228962956761204551333919383448435161442120586621313906362306779314067528847303959375756775650035858517716009912267739042470014925532875980800000000000) * (756070736951228962956761204551333919383448435161442120586621313906362306779314067528847303959375756775650035858517716009912267739042470014925532875980800000000000 : Int) = (-42250869185292548740187571949425341365857218095108997162124465199583333166714584849954190993630472811114482040348436533889357892941161913155577267434070539558737 : Int) * 756070736951228962956761204551333919383448435161442120586621313906362306779314067528847303959375756775650035858517716009912267739042470014925532875980800000000000 * 1039753787269 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F01LogY) * q11EdgeS003G002082F01LogP6) / ((1 : Rat) - (q11EdgeS003G002082F01LogY ^ 2))))) + ((q11EdgeS003G002082F01LogUp - q11EdgeS003G002082F01LogDown) / q11EdgeS003G002082F01LogDown)) = N3.frac (-42250869185292548740187571949425341365857218095108997162124465199583333166714584849954190993630472811114482040348436533889357892941161913155577267434070539558737) (756070736951228962956761204551333919383448435161442120586621313906362306779314067528847303959375756775650035858517716009912267739042470014925532875980800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G002082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (756070736951228962956761204551333919383448435161442120586621313906362306779314067528847303959375756775650035858517716009912267739042470014925532875980800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7383503290539345341374621138196620306478988624623458208853723768616819402141738940711399452728278874762207381430837070409299489639086621239507156992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42250869185292548740187571949425341365857218095108997162124465199583333166714584849954190993630472811114482040348436533889357892941161913155577267434070539558737 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 756070736951228962956761204551333919383448435161442120586621313906362306779314067528847303959375756775650035858517716009912267739042470014925532875980800000000000) * (7383503290539345341374621138196620306478988624623458208853723768616819402141738940711399452728278874762207381430837070409299489639086621239507156992000000000000000000000 : Int) = (20058811809582081201828429121835580037310756966312222778969805162389364179577716022570968133823323141524876919609866954520300731230154321365761400690442507957965477586999 : Int) * 756070736951228962956761204551333919383448435161442120586621313906362306779314067528847303959375756775650035858517716009912267739042470014925532875980800000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F01LogY) * q11EdgeS003G002082F01LogP6) / ((1 : Rat) - (q11EdgeS003G002082F01LogY ^ 2))))) + ((q11EdgeS003G002082F01LogUp - q11EdgeS003G002082F01LogDown) / q11EdgeS003G002082F01LogDown)) + ((q11EdgeS003G002082F01LogK : Rat) * L2.hi)) = N3.frac (20058811809582081201828429121835580037310756966312222778969805162389364179577716022570968133823323141524876919609866954520300731230154321365761400690442507957965477586999) (7383503290539345341374621138196620306478988624623458208853723768616819402141738940711399452728278874762207381430837070409299489639086621239507156992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7383503290539345341374621138196620306478988624623458208853723768616819402141738940711399452728278874762207381430837070409299489639086621239507156992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2987050449650 : Int) * 7383503290539345341374621138196620306478988624623458208853723768616819402141738940711399452728278874762207381430837070409299489639086621239507156992000000000000000000000 ≤ (20058811809574979998057476666878168705418064702527516886898750739851181872777547846704726986138183372623920720226497133968625983345894888547383816732410002718284030990281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 432307417122668057744700993775172212983409050874320350894339214740299391137660009699255972257031841879219634455947794824347565362986804345046051405059671630691545645056 rfl
  have hInt115 : (20058811809574979998057476666878168705418064702527516886898750739851181872777547846704726986138183372623920720226497133968625983345894888547383816732410002718284030990281 : Int) * 1099511627776 < ((2987050449650 : Int)+1) * 7383503290539345341374621138196620306478988624623458208853723768616819402141738940711399452728278874762207381430837070409299489639086621239507156992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6951195873416677283629920144421448093495579573749137857959384553876520011004078931012143480471247032882987746974889275584951924276099816894461105586940328369308454354943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082F01LogY) * q11EdgeS003G002082F01LogP6) / ((1 : Rat) - (q11EdgeS003G002082F01LogY ^ 2))))) + ((q11EdgeS003G002082F01LogK : Rat) * L2.lo))) = N3.frac (2987050449650) 1099511627776 := root129_rdn_cert (2987050449650 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7383503290539345341374621138196620306478988624623458208853723768616819402141738940711399452728278874762207381430837070409299489639086621239507156992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2987050449652 : Int)-1) * 7383503290539345341374621138196620306478988624623458208853723768616819402141738940711399452728278874762207381430837070409299489639086621239507156992000000000000000000000 < (20058811809582081201828429121835580037310756966312222778969805162389364179577716022570968133823323141524876919609866954520300731230154321365761400690442507957965477586999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856660243952325932496734140100805819468770230714082119681145108219024986239364206826298149891566274004371111990031093551549102140752888191963600814456046894515144884223 rfl
  have hInt119 : (20058811809582081201828429121835580037310756966312222778969805162389364179577716022570968133823323141524876919609866954520300731230154321365761400690442507957965477586999 : Int) * 1099511627776 ≤ (2987050449652 : Int) * 7383503290539345341374621138196620306478988624623458208853723768616819402141738940711399452728278874762207381430837070409299489639086621239507156992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6526843046587019408877886998095814487010218393909376089172578660397794415902374733885101302836712600757836269440805976857750387498333733047543556177543953105484855115776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F01LogY) * q11EdgeS003G002082F01LogP6) / ((1 : Rat) - (q11EdgeS003G002082F01LogY ^ 2))))) + ((q11EdgeS003G002082F01LogUp - q11EdgeS003G002082F01LogDown) / q11EdgeS003G002082F01LogDown)) + ((q11EdgeS003G002082F01LogK : Rat) * L2.hi))) = N3.frac (2987050449652) 1099511627776 := root129_rup_cert (2987050449652 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G002082F01LogPositive.lo = N3.frac (1493525224825) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G002082F01LogPositive.hi = N3.frac (746762612413) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2987050449650 : Int) * 549755813888 = (1493525224825 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082F01LogY) * q11EdgeS003G002082F01LogP6) / ((1 : Rat) - (q11EdgeS003G002082F01LogY ^ 2))))) + ((q11EdgeS003G002082F01LogK : Rat) * L2.lo))) = q11EdgeS003G002082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2987050449652 : Int) * 274877906944 = (746762612413 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G002082F01LogY * q11EdgeS003G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082F01LogY) * q11EdgeS003G002082F01LogP6) / ((1 : Rat) - (q11EdgeS003G002082F01LogY ^ 2))))) + ((q11EdgeS003G002082F01LogUp - q11EdgeS003G002082F01LogDown) / q11EdgeS003G002082F01LogDown)) + ((q11EdgeS003G002082F01LogK : Rat) * L2.hi))) = q11EdgeS003G002082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G002082F01LogValue : QI := ⟨((1493525224825 : Rat) / 549755813888), ((746762612413 : Rat) / 274877906944)⟩
theorem q11EdgeS003G002082F01LogValue_exact : logI q11EdgeS003G002082F01LogArgument = q11EdgeS003G002082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082F01LogArgument q11EdgeS003G002082F01LogK q11EdgeS003G002082F01LogPositive q11EdgeS003G002082F01LogValue q11EdgeS003G002082F01LogK_exact q11EdgeS003G002082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F01LogArgument = N3.frac (385007957229979619427203024407807537473816281) (25445971617497494354832848259288682025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt7 : (0 : Int) * 25445971617497494354832848259288682025000000 < (385007957229979619427203024407807537473816281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385007957229979619427203024407807537473816280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082F01LogPositive.lo = N3.frac (1493525224825) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G002082F01LogPositive.hi = N3.frac (746762612413) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G002082F01LogValue.lo = N3.frac (1493525224825) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G002082F01LogValue.hi = N3.frac (746762612413) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1493525224825 : Int) * 549755813888 = (1493525224825 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G002082F01LogPositive.lo = q11EdgeS003G002082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746762612413 : Int) * 274877906944 = (746762612413 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G002082F01LogPositive.hi = q11EdgeS003G002082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082F01AtanMagnitude : Rat := ((19591931154451086055909 : Rat) / 1078976769550000000000)
def q11EdgeS003G002082F01AtanReduced : Rat := ((1078976769550000000000 : Rat) / 19591931154451086055909)
def q11EdgeS003G002082F01AtanRatio : Rat := ((1078976769550000000000 : Rat) / 19591931154451086055909)
def q11EdgeS003G002082F01AtanDown : Rat := ((15138215509 : Rat) / 274877906944)
def q11EdgeS003G002082F01AtanUp : Rat := ((60552862037 : Rat) / 1099511627776)
def q11EdgeS003G002082F01AtanIndex : Nat := 0
theorem q11EdgeS003G002082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082F01AtanArgument = q11EdgeS003G002082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082F01AtanArgument = N3.frac (19591931154451086055909) (1078976769550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (0 : Int) * 1078976769550000000000 ≤ (19591931154451086055909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19591931154451086055909 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082F01AtanMagnitude = N3.frac (19591931154451086055909) (1078976769550000000000) := rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19591931154451086055909 : Int) * 1078976769550000000000 = (19591931154451086055909 : Int) * 1078976769550000000000 := rfl
  have hBridge11 : q11EdgeS003G002082F01AtanArgument = q11EdgeS003G002082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082F01AtanMagnitude = q11EdgeS003G002082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G002082F01AtanMagnitude = N3.frac (19591931154451086055909) (1078976769550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (1 : Int) * 1078976769550000000000 < (19591931154451086055909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18512954384901086055908 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19591931154451086055909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19591931154451086055909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1078976769550000000000 * (19591931154451086055909 : Int) = (1078976769550000000000 : Int) * 1 * (19591931154451086055909 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082F01AtanMagnitude) = N3.frac (1078976769550000000000) (19591931154451086055909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082F01AtanReduced = N3.frac (1078976769550000000000) (19591931154451086055909) := rfl
  have hInt14 : (19591931154451086055909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19591931154451086055909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1078976769550000000000 : Int) * 19591931154451086055909 = (1078976769550000000000 : Int) * 19591931154451086055909 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082F01AtanMagnitude) = q11EdgeS003G002082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082F01AtanIndex_exact : atIdx q11EdgeS003G002082F01AtanReduced = q11EdgeS003G002082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G002082F01AtanReduced = N3.frac (1078976769550000000000) (19591931154451086055909) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19591931154451086055909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19591931154451086055908 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1078976769550000000000 : Int) * 8 < (1 : Int) * 19591931154451086055909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10960116998051086055908 rfl
  have hBridge13 : q11EdgeS003G002082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G002082F01AtanIndex]
theorem q11EdgeS003G002082F01AtanRatio_exact : (q11EdgeS003G002082F01AtanReduced - (q11EdgeS003G002082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082F01AtanReduced * ((q11EdgeS003G002082F01AtanIndex : Rat) / 4)) = q11EdgeS003G002082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G002082F01AtanReduced = N3.frac (1078976769550000000000) (19591931154451086055909) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G002082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G002082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G002082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19591931154451086055909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19591931154451086055909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1078976769550000000000 : Int) * 1 - (0 : Int) * 19591931154451086055909) * (19591931154451086055909 : Int) = (1078976769550000000000 : Int) * 19591931154451086055909 * 1 := rfl
  have hBridge16 : (q11EdgeS003G002082F01AtanReduced - ((q11EdgeS003G002082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1078976769550000000000) (19591931154451086055909) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19591931154451086055909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078976769550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19591931154451086055909 * 1 := rfl
  have hBridge22 : (q11EdgeS003G002082F01AtanReduced * ((q11EdgeS003G002082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082F01AtanReduced * ((q11EdgeS003G002082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19591931154451086055909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19591931154451086055909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1078976769550000000000 : Int) * 1 * (19591931154451086055909 : Int) = (1078976769550000000000 : Int) * 19591931154451086055909 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082F01AtanReduced - ((q11EdgeS003G002082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082F01AtanReduced * ((q11EdgeS003G002082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1078976769550000000000) (19591931154451086055909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082F01AtanRatio = N3.frac (1078976769550000000000) (19591931154451086055909) := rfl
  have hInt35 : (19591931154451086055909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19591931154451086055909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1078976769550000000000 : Int) * 19591931154451086055909 = (1078976769550000000000 : Int) * 19591931154451086055909 := rfl
  have hBridge38 : ((q11EdgeS003G002082F01AtanReduced - ((q11EdgeS003G002082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082F01AtanReduced * ((q11EdgeS003G002082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082F01AtanDown_exact : rdn q11EdgeS003G002082F01AtanRatio = q11EdgeS003G002082F01AtanDown := by
  have hBridge1 : q11EdgeS003G002082F01AtanRatio = N3.frac (1078976769550000000000) (19591931154451086055909) := rfl
  have hInt2 : 0 < (19591931154451086055909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60552862036 : Int) * 19591931154451086055909 ≤ (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6123709766978940429276 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 < ((60552862036 : Int)+1) * 19591931154451086055909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13468221387472145626632 rfl
  have hBridge5 : (rdn q11EdgeS003G002082F01AtanRatio) = N3.frac (60552862036) 1099511627776 := root129_rdn_cert (60552862036 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60552862036 : Int) * 274877906944 = (15138215509 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082F01AtanRatio) = q11EdgeS003G002082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082F01AtanUp_exact : rup q11EdgeS003G002082F01AtanRatio = q11EdgeS003G002082F01AtanUp := by
  have hBridge1 : q11EdgeS003G002082F01AtanRatio = N3.frac (1078976769550000000000) (19591931154451086055909) := rfl
  have hInt2 : 0 < (19591931154451086055909 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60552862037 : Int)-1) * 19591931154451086055909 < (1078976769550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6123709766978940429275 rfl
  have hInt4 : (1078976769550000000000 : Int) * 1099511627776 ≤ (60552862037 : Int) * 19591931154451086055909 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13468221387472145626633 rfl
  have hBridge5 : (rup q11EdgeS003G002082F01AtanRatio) = N3.frac (60552862037) 1099511627776 := root129_rup_cert (60552862037 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082F01AtanUp = N3.frac (60552862037) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60552862037 : Int) * 1099511627776 = (60552862037 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082F01AtanRatio) = q11EdgeS003G002082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082F01AtanH0 : Rat := ((8524385825908662555128534718939149973577799127397269667882554216092275256729862213815744090053293537292034195805597373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G002082F01AtanH1 : Rat := ((37576068007177342215147448926139961975104331166081852266011553066424171971794189127144108866907 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G002082F01AtanH2 : Rat := ((298285802019997668053715135405142345193201435755579791405946363082089933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G002082F01AtanH3 : Rat := ((563860119790636294813735945261285556564976611215 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G002082F01AtanH4 : Rat := ((829074010865885204448767 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G002082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082F01AtanP1 : Rat := ((229165568796928129081 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G002082F01AtanP2 : Rat := ((52516857922019599347143808936542997904561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G002082F01AtanP3 : Rat := ((12035055617127082520528412853358876768072870927640701126638441 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G002082F01AtanP4 : Rat := ((2758020366001592750342631124979093533127066200967417155841439140638549636864602721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G002082F01AtanP5 : Rat := ((632043305928266901781895427566959101788698236712559264990742024847445414867874219424170321360871829401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G002082F01AtanP6 : Rat := ((144842563707342141094032135804847348803102116237743623069089433890039486494788329359823487120744049112685381611576738910481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G002082F01AtanH6_exact : hsum (-q11EdgeS003G002082F01AtanDown ^ 2) 6 0 = q11EdgeS003G002082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge8 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (-229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082F01AtanH5_exact : hsum (-q11EdgeS003G002082F01AtanDown ^ 2) 5 1 = q11EdgeS003G002082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge8 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (-229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-229165568796928129081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH6)) = q11EdgeS003G002082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F01AtanDown ^ 2) 5 0 q11EdgeS003G002082F01AtanH6 q11EdgeS003G002082F01AtanH5 q11EdgeS003G002082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1fe830de8d5797ac : q11EdgeS003G002082F01AtanH4 = N3.frac (829074010865885204448767) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanH4_exact : hsum (-q11EdgeS003G002082F01AtanDown ^ 2) 4 2 = q11EdgeS003G002082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge8 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (-229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F01AtanH4 = N3.frac (829074010865885204448767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1fe830de8d5797ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-229165568796928129081 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-229165568796928129081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH5) = N3.frac (-229165568796928129081) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-229165568796928129081 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829074010865885204448767 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH5)) = N3.frac (829074010865885204448767) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829074010865885204448767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829074010865885204448767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH5)) = q11EdgeS003G002082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F01AtanDown ^ 2) 4 1 q11EdgeS003G002082F01AtanH5 q11EdgeS003G002082F01AtanH4 q11EdgeS003G002082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b320e164a2a525b5 : q11EdgeS003G002082F01AtanH3 = N3.frac (563860119790636294813735945261285556564976611215) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanH3_exact : hsum (-q11EdgeS003G002082F01AtanDown ^ 2) 3 3 = q11EdgeS003G002082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge8 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (-229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F01AtanH3 = N3.frac (563860119790636294813735945261285556564976611215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b320e164a2a525b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F01AtanH4 = N3.frac (829074010865885204448767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1fe830de8d5797ac
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-229165568796928129081 : Int) * (829074010865885204448767 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-189995217274831155049328377244931063227293127 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH4) = N3.frac (-189995217274831155049328377244931063227293127) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-189995217274831155049328377244931063227293127 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563860119790636294813735945261285556564976611215 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH4)) = N3.frac (563860119790636294813735945261285556564976611215) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563860119790636294813735945261285556564976611215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563860119790636294813735945261285556564976611215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH4)) = q11EdgeS003G002082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F01AtanDown ^ 2) 3 2 q11EdgeS003G002082F01AtanH4 q11EdgeS003G002082F01AtanH3 q11EdgeS003G002082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0a5c5741aa9c9e86 : q11EdgeS003G002082F01AtanH2 = N3.frac (298285802019997668053715135405142345193201435755579791405946363082089933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanH2_exact : hsum (-q11EdgeS003G002082F01AtanDown ^ 2) 2 4 = q11EdgeS003G002082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge8 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (-229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F01AtanH2 = N3.frac (298285802019997668053715135405142345193201435755579791405946363082089933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0a5c5741aa9c9e86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F01AtanH3 = N3.frac (563860119790636294813735945261285556564976611215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b320e164a2a525b5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-229165568796928129081 : Int) * (563860119790636294813735945261285556564976611215 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-129217325073725197910545575946263943217444320310015252906093472243415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH3) = N3.frac (-129217325073725197910545575946263943217444320310015252906093472243415) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-129217325073725197910545575946263943217444320310015252906093472243415 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298285802019997668053715135405142345193201435755579791405946363082089933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH3)) = N3.frac (298285802019997668053715135405142345193201435755579791405946363082089933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298285802019997668053715135405142345193201435755579791405946363082089933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298285802019997668053715135405142345193201435755579791405946363082089933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH3)) = q11EdgeS003G002082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F01AtanDown ^ 2) 2 3 q11EdgeS003G002082F01AtanH3 q11EdgeS003G002082F01AtanH2 q11EdgeS003G002082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_233d270cad868658 : q11EdgeS003G002082F01AtanH1 = N3.frac (37576068007177342215147448926139961975104331166081852266011553066424171971794189127144108866907) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanH1_exact : hsum (-q11EdgeS003G002082F01AtanDown ^ 2) 1 5 = q11EdgeS003G002082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge8 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (-229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F01AtanH1 = N3.frac (37576068007177342215147448926139961975104331166081852266011553066424171971794189127144108866907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_233d270cad868658
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F01AtanH2 = N3.frac (298285802019997668053715135405142345193201435755579791405946363082089933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0a5c5741aa9c9e86
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-229165568796928129081 : Int) * (298285802019997668053715135405142345193201435755579791405946363082089933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-68356835483960659093427395665346441126804748864649645744322437644794447832273203125074641573 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH2) = N3.frac (-68356835483960659093427395665346441126804748864649645744322437644794447832273203125074641573) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-68356835483960659093427395665346441126804748864649645744322437644794447832273203125074641573 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37576068007177342215147448926139961975104331166081852266011553066424171971794189127144108866907 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH2)) = N3.frac (37576068007177342215147448926139961975104331166081852266011553066424171971794189127144108866907) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37576068007177342215147448926139961975104331166081852266011553066424171971794189127144108866907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37576068007177342215147448926139961975104331166081852266011553066424171971794189127144108866907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH2)) = q11EdgeS003G002082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F01AtanDown ^ 2) 1 4 q11EdgeS003G002082F01AtanH2 q11EdgeS003G002082F01AtanH1 q11EdgeS003G002082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b5114178ae299159 : q11EdgeS003G002082F01AtanH0 = N3.frac (8524385825908662555128534718939149973577799127397269667882554216092275256729862213815744090053293537292034195805597373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanH0_exact : hsum (-q11EdgeS003G002082F01AtanDown ^ 2) 0 6 = q11EdgeS003G002082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge8 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (-229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082F01AtanH0 = N3.frac (8524385825908662555128534718939149973577799127397269667882554216092275256729862213815744090053293537292034195805597373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b5114178ae299159
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082F01AtanH1 = N3.frac (37576068007177342215147448926139961975104331166081852266011553066424171971794189127144108866907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_233d270cad868658
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-229165568796928129081 : Int) * (37576068007177342215147448926139961975104331166081852266011553066424171971794189127144108866907 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-8611140998016849280644902748201391084781908362903626144998074264688864410002459218657945770221006170151178345222467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH1) = N3.frac (-8611140998016849280644902748201391084781908362903626144998074264688864410002459218657945770221006170151178345222467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-8611140998016849280644902748201391084781908362903626144998074264688864410002459218657945770221006170151178345222467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8524385825908662555128534718939149973577799127397269667882554216092275256729862213815744090053293537292034195805597373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH1)) = N3.frac (8524385825908662555128534718939149973577799127397269667882554216092275256729862213815744090053293537292034195805597373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8524385825908662555128534718939149973577799127397269667882554216092275256729862213815744090053293537292034195805597373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8524385825908662555128534718939149973577799127397269667882554216092275256729862213815744090053293537292034195805597373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082F01AtanDown ^ 2)) * q11EdgeS003G002082F01AtanH1)) = q11EdgeS003G002082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082F01AtanDown ^ 2) 0 5 q11EdgeS003G002082F01AtanH1 q11EdgeS003G002082F01AtanH0 q11EdgeS003G002082F01AtanH1_exact hBridge33
theorem q11EdgeS003G002082F01AtanP0_exact : (q11EdgeS003G002082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G002082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_40aa55deadeff5da : q11EdgeS003G002082F01AtanP1 = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanP1_exact : (q11EdgeS003G002082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G002082F01AtanP1 = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_40aa55deadeff5da
  have hBridge2 : q11EdgeS003G002082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge10 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (229165568796928129081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F01AtanP0 * (q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229165568796928129081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (229165568796928129081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F01AtanP0 * (q11EdgeS003G002082F01AtanDown ^ 2)) = q11EdgeS003G002082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F01AtanDown ^ 2) 0 q11EdgeS003G002082F01AtanP0 q11EdgeS003G002082F01AtanP1 q11EdgeS003G002082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd88e9ecef26f8e0 : q11EdgeS003G002082F01AtanP2 = N3.frac (52516857922019599347143808936542997904561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanP2_exact : (q11EdgeS003G002082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G002082F01AtanP2 = N3.frac (52516857922019599347143808936542997904561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bd88e9ecef26f8e0
  have hBridge2 : q11EdgeS003G002082F01AtanP1 = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_40aa55deadeff5da
  have hBridge3 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge10 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (229165568796928129081 : Int) * (229165568796928129081 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (52516857922019599347143808936542997904561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F01AtanP1 * (q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (52516857922019599347143808936542997904561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52516857922019599347143808936542997904561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (52516857922019599347143808936542997904561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F01AtanP1 * (q11EdgeS003G002082F01AtanDown ^ 2)) = q11EdgeS003G002082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F01AtanDown ^ 2) 1 q11EdgeS003G002082F01AtanP1 q11EdgeS003G002082F01AtanP2 q11EdgeS003G002082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4ad6ae51f2605048 : q11EdgeS003G002082F01AtanP3 = N3.frac (12035055617127082520528412853358876768072870927640701126638441) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanP3_exact : (q11EdgeS003G002082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G002082F01AtanP3 = N3.frac (12035055617127082520528412853358876768072870927640701126638441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4ad6ae51f2605048
  have hBridge2 : q11EdgeS003G002082F01AtanP2 = N3.frac (52516857922019599347143808936542997904561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bd88e9ecef26f8e0
  have hBridge3 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge10 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52516857922019599347143808936542997904561 : Int) * (229165568796928129081 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (12035055617127082520528412853358876768072870927640701126638441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F01AtanP2 * (q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (12035055617127082520528412853358876768072870927640701126638441) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12035055617127082520528412853358876768072870927640701126638441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (12035055617127082520528412853358876768072870927640701126638441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F01AtanP2 * (q11EdgeS003G002082F01AtanDown ^ 2)) = q11EdgeS003G002082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F01AtanDown ^ 2) 2 q11EdgeS003G002082F01AtanP2 q11EdgeS003G002082F01AtanP3 q11EdgeS003G002082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b230f6ac13b9d9f6 : q11EdgeS003G002082F01AtanP4 = N3.frac (2758020366001592750342631124979093533127066200967417155841439140638549636864602721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanP4_exact : (q11EdgeS003G002082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G002082F01AtanP4 = N3.frac (2758020366001592750342631124979093533127066200967417155841439140638549636864602721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b230f6ac13b9d9f6
  have hBridge2 : q11EdgeS003G002082F01AtanP3 = N3.frac (12035055617127082520528412853358876768072870927640701126638441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4ad6ae51f2605048
  have hBridge3 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge10 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12035055617127082520528412853358876768072870927640701126638441 : Int) * (229165568796928129081 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2758020366001592750342631124979093533127066200967417155841439140638549636864602721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F01AtanP3 * (q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (2758020366001592750342631124979093533127066200967417155841439140638549636864602721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2758020366001592750342631124979093533127066200967417155841439140638549636864602721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2758020366001592750342631124979093533127066200967417155841439140638549636864602721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F01AtanP3 * (q11EdgeS003G002082F01AtanDown ^ 2)) = q11EdgeS003G002082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F01AtanDown ^ 2) 3 q11EdgeS003G002082F01AtanP3 q11EdgeS003G002082F01AtanP4 q11EdgeS003G002082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_185c9e7c882c3d1d : q11EdgeS003G002082F01AtanP5 = N3.frac (632043305928266901781895427566959101788698236712559264990742024847445414867874219424170321360871829401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanP5_exact : (q11EdgeS003G002082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G002082F01AtanP5 = N3.frac (632043305928266901781895427566959101788698236712559264990742024847445414867874219424170321360871829401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_185c9e7c882c3d1d
  have hBridge2 : q11EdgeS003G002082F01AtanP4 = N3.frac (2758020366001592750342631124979093533127066200967417155841439140638549636864602721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b230f6ac13b9d9f6
  have hBridge3 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge10 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2758020366001592750342631124979093533127066200967417155841439140638549636864602721 : Int) * (229165568796928129081 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (632043305928266901781895427566959101788698236712559264990742024847445414867874219424170321360871829401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F01AtanP4 * (q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (632043305928266901781895427566959101788698236712559264990742024847445414867874219424170321360871829401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (632043305928266901781895427566959101788698236712559264990742024847445414867874219424170321360871829401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (632043305928266901781895427566959101788698236712559264990742024847445414867874219424170321360871829401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F01AtanP4 * (q11EdgeS003G002082F01AtanDown ^ 2)) = q11EdgeS003G002082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F01AtanDown ^ 2) 4 q11EdgeS003G002082F01AtanP4 q11EdgeS003G002082F01AtanP5 q11EdgeS003G002082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_18c27295e3b15656 : q11EdgeS003G002082F01AtanP6 = N3.frac (144842563707342141094032135804847348803102116237743623069089433890039486494788329359823487120744049112685381611576738910481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanP6_exact : (q11EdgeS003G002082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G002082F01AtanP6 = N3.frac (144842563707342141094032135804847348803102116237743623069089433890039486494788329359823487120744049112685381611576738910481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_18c27295e3b15656
  have hBridge2 : q11EdgeS003G002082F01AtanP5 = N3.frac (632043305928266901781895427566959101788698236712559264990742024847445414867874219424170321360871829401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_185c9e7c882c3d1d
  have hBridge3 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15138215509 : Int) * (15138215509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (229165568796928129081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082F01AtanDown ^ 2) = (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanDown) := pow_two q11EdgeS003G002082F01AtanDown
  have hBridge10 : (q11EdgeS003G002082F01AtanDown ^ 2) = N3.frac (229165568796928129081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (632043305928266901781895427566959101788698236712559264990742024847445414867874219424170321360871829401 : Int) * (229165568796928129081 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (144842563707342141094032135804847348803102116237743623069089433890039486494788329359823487120744049112685381611576738910481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082F01AtanP5 * (q11EdgeS003G002082F01AtanDown ^ 2)) = N3.frac (144842563707342141094032135804847348803102116237743623069089433890039486494788329359823487120744049112685381611576738910481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144842563707342141094032135804847348803102116237743623069089433890039486494788329359823487120744049112685381611576738910481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (144842563707342141094032135804847348803102116237743623069089433890039486494788329359823487120744049112685381611576738910481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082F01AtanP5 * (q11EdgeS003G002082F01AtanDown ^ 2)) = q11EdgeS003G002082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082F01AtanDown ^ 2) 5 q11EdgeS003G002082F01AtanP5 q11EdgeS003G002082F01AtanP6 q11EdgeS003G002082F01AtanP5_exact hBridge19
def q11EdgeS003G002082F01AtanSeries : QI := ⟨((126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691 : Rat) / (45045 * 2 ^ 494)), ((126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G002082F01AtanShifted : QI := ⟨((126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691 : Rat) / (45045 * 2 ^ 494)), ((126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G002082F01AtanPositive : QI := ⟨((66608634594324725805386211700015949951216616911690121061732054315183885732780382681297334506772621403882824180232656383457619010803583388763131099272568588684454321063 : Rat) / (859165191650390625 * 2 ^ 494)), ((66608634594364692465468769281108258796429353983038345535537386301946716589566094768835503502491021856854078251701791439086534087919784403932085437074805574144507978841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G002082F01AtanValue : QI := ⟨((833308535769 : Rat) / 549755813888), ((416654267885 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a8dd733a16d44084 : q11EdgeS003G002082F01AtanSeries.lo = N3.frac (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02739fc43d191751 : q11EdgeS003G002082F01AtanSeries.hi = N3.frac (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanSeries_exact : atser q11EdgeS003G002082F01AtanRatio = q11EdgeS003G002082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082F01AtanRatio q11EdgeS003G002082F01AtanDown q11EdgeS003G002082F01AtanUp q11EdgeS003G002082F01AtanH0 q11EdgeS003G002082F01AtanP6 q11EdgeS003G002082F01AtanSeries
    q11EdgeS003G002082F01AtanDown_exact q11EdgeS003G002082F01AtanUp_exact q11EdgeS003G002082F01AtanH0_exact q11EdgeS003G002082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F01AtanDown = N3.frac (15138215509) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G002082F01AtanUp = N3.frac (60552862037) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082F01AtanH0 = N3.frac (8524385825908662555128534718939149973577799127397269667882554216092275256729862213815744090053293537292034195805597373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b5114178ae299159
  have hBridge7 : q11EdgeS003G002082F01AtanP6 = N3.frac (144842563707342141094032135804847348803102116237743623069089433890039486494788329359823487120744049112685381611576738910481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_18c27295e3b15656
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (15138215509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15138215509 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G002082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15138215509 : Int) * (8524385825908662555128534718939149973577799127397269667882554216092275256729862213815744090053293537292034195805597373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (129043989714470289509494351770689596157292378968452014490594961424581418666524956788618571252419860862763741925102636900958257857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanH0) = N3.frac (129043989714470289509494351770689596157292378968452014490594961424581418666524956788618571252419860862763741925102636900958257857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15138215509 : Int) * (144842563707342141094032135804847348803102116237743623069089433890039486494788329359823487120744049112685381611576738910481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2192657944277807337478943505585334333028653043340931245910339846622225955077800735187079954233709319897111532549954402918287236849829 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanP6) = N3.frac (2192657944277807337478943505585334333028653043340931245910339846622225955077800735187079954233709319897111532549954402918287236849829) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2192657944277807337478943505585334333028653043340931245910339846622225955077800735187079954233709319897111532549954402918287236849829 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2192657944277807337478943505585334333028653043340931245910339846622225955077800735187079954233709319897111532549954402918287236849829 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanP6) / (13 : Rat)) = N3.frac (2192657944277807337478943505585334333028653043340931245910339846622225955077800735187079954233709319897111532549954402918287236849829) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((129043989714470289509494351770689596157292378968452014490594961424581418666524956788618571252419860862763741925102636900958257857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2192657944277807337478943505585334333028653043340931245910339846622225955077800735187079954233709319897111532549954402918287236849829 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanH0) - ((q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanP6) / (13 : Rat))) = N3.frac (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((129043989714470289509494351770689596157292378968452014490594961424581418666524956788618571252419860862763741925102636900958257857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2192657944277807337478943505585334333028653043340931245910339846622225955077800735187079954233709319897111532549954402918287236849829 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (126753746463425072181346412933545437473593941925247079942730203773059219569149624307976635334228375953619746973698839946287226682923198902232415974627661 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanH0) + ((q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanP6) / (13 : Rat))) = N3.frac (126753746463425072181346412933545437473593941925247079942730203773059219569149624307976635334228375953619746973698839946287226682923198902232415974627661) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60552862037 : Int) * 274877906944 - (15138215509 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G002082F01AtanUp - q11EdgeS003G002082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((126753746463425072181346412933545437473593941925247079942730203773059219569149624307976635334228375953619746973698839946287226682923198902232415974627661 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanH0) + ((q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G002082F01AtanUp - q11EdgeS003G002082F01AtanDown)) = N3.frac (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G002082F01AtanSeries.lo = N3.frac (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a8dd733a16d44084
  have hBridge52 : q11EdgeS003G002082F01AtanSeries.hi = N3.frac (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02739fc43d191751
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanH0) - ((q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanP6) / (13 : Rat))) = q11EdgeS003G002082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanH0) + ((q11EdgeS003G002082F01AtanDown * q11EdgeS003G002082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G002082F01AtanUp - q11EdgeS003G002082F01AtanDown)) = q11EdgeS003G002082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_495bf5bb965efd56 : q11EdgeS003G002082F01AtanShifted.lo = N3.frac (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be84ac1386f16d2f : q11EdgeS003G002082F01AtanShifted.hi = N3.frac (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanShifted_exact : atanS q11EdgeS003G002082F01AtanReduced = q11EdgeS003G002082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082F01AtanReduced q11EdgeS003G002082F01AtanRatio q11EdgeS003G002082F01AtanIndex q11EdgeS003G002082F01AtanSeries q11EdgeS003G002082F01AtanShifted
    q11EdgeS003G002082F01AtanIndex_exact q11EdgeS003G002082F01AtanRatio_exact q11EdgeS003G002082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F01AtanSeries.lo = N3.frac (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a8dd733a16d44084
  have hBridge5 : q11EdgeS003G002082F01AtanSeries.hi = N3.frac (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02739fc43d191751
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G002082F01AtanSeries.lo) = N3.frac (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G002082F01AtanSeries.hi) = N3.frac (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G002082F01AtanShifted.lo = N3.frac (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_495bf5bb965efd56
  have hBridge17 : q11EdgeS003G002082F01AtanShifted.hi = N3.frac (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be84ac1386f16d2f
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G002082F01AtanSeries.lo) = q11EdgeS003G002082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G002082F01AtanSeries.hi) = q11EdgeS003G002082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G002082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_389070ec327b748d : q11EdgeS003G002082F01AtanPositive.lo = N3.frac (66608634594324725805386211700015949951216616911690121061732054315183885732780382681297334506772621403882824180232656383457619010803583388763131099272568588684454321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d70a385035fbe362 : q11EdgeS003G002082F01AtanPositive.hi = N3.frac (66608634594364692465468769281108258796429353983038345535537386301946716589566094768835503502491021856854078251701791439086534087919784403932085437074805574144507978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082F01AtanPositive_exact : atanP q11EdgeS003G002082F01AtanMagnitude = q11EdgeS003G002082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082F01AtanMagnitude q11EdgeS003G002082F01AtanReduced q11EdgeS003G002082F01AtanShifted q11EdgeS003G002082F01AtanPositive
    q11EdgeS003G002082F01AtanReduced_exact q11EdgeS003G002082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F01AtanMagnitude = N3.frac (19591931154451086055909) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (1 : Int) * 1078976769550000000000 < (19591931154451086055909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18512954384901086055908 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082F01AtanShifted.lo = N3.frac (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_495bf5bb965efd56
  have hBridge24 : q11EdgeS003G002082F01AtanShifted.hi = N3.frac (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be84ac1386f16d2f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (126753746465520461002843732126172272092878112437244505548628459262683522034563505698892987939426985609901441681582651004575499321964227134575516594116941 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66608634594324725805386211700015949951216616911690121061732054315183885732780382681297334506772621403882824180232656383457619010803583388763131099272568588684454321063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082F01AtanShifted.hi) = N3.frac (66608634594324725805386211700015949951216616911690121061732054315183885732780382681297334506772621403882824180232656383457619010803583388763131099272568588684454321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (126753746463425056986226859088340588744515448218880152054164613420405685410494487215950766645069281107155664134093253059304306111739186678501864605312691 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66608634594364692465468769281108258796429353983038345535537386301946716589566094768835503502491021856854078251701791439086534087919784403932085437074805574144507978841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082F01AtanShifted.lo) = N3.frac (66608634594364692465468769281108258796429353983038345535537386301946716589566094768835503502491021856854078251701791439086534087919784403932085437074805574144507978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082F01AtanPositive.lo = N3.frac (66608634594324725805386211700015949951216616911690121061732054315183885732780382681297334506772621403882824180232656383457619010803583388763131099272568588684454321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_389070ec327b748d
  have hBridge46 : q11EdgeS003G002082F01AtanPositive.hi = N3.frac (66608634594364692465468769281108258796429353983038345535537386301946716589566094768835503502491021856854078251701791439086534087919784403932085437074805574144507978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d70a385035fbe362
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66608634594324725805386211700015949951216616911690121061732054315183885732780382681297334506772621403882824180232656383457619010803583388763131099272568588684454321063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66608634594324725805386211700015949951216616911690121061732054315183885732780382681297334506772621403882824180232656383457619010803583388763131099272568588684454321063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082F01AtanShifted.hi) = q11EdgeS003G002082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66608634594364692465468769281108258796429353983038345535537386301946716589566094768835503502491021856854078251701791439086534087919784403932085437074805574144507978841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66608634594364692465468769281108258796429353983038345535537386301946716589566094768835503502491021856854078251701791439086534087919784403932085437074805574144507978841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082F01AtanShifted.lo) = q11EdgeS003G002082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082F01AtanValue_exact : atanI q11EdgeS003G002082F01AtanArgument = q11EdgeS003G002082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082F01AtanArgument q11EdgeS003G002082F01AtanMagnitude q11EdgeS003G002082F01AtanPositive q11EdgeS003G002082F01AtanValue
    q11EdgeS003G002082F01AtanMagnitude_exact q11EdgeS003G002082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F01AtanArgument = N3.frac (19591931154451086055909) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (0 : Int) * 1078976769550000000000 ≤ (19591931154451086055909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19591931154451086055909 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082F01AtanPositive.lo = N3.frac (66608634594324725805386211700015949951216616911690121061732054315183885732780382681297334506772621403882824180232656383457619010803583388763131099272568588684454321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_389070ec327b748d
  have hBridge10 : q11EdgeS003G002082F01AtanPositive.hi = N3.frac (66608634594364692465468769281108258796429353983038345535537386301946716589566094768835503502491021856854078251701791439086534087919784403932085437074805574144507978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d70a385035fbe362
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1666617071538 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66608634594324725805386211700015949951216616911690121061732054315183885732780382681297334506772621403882824180232656383457619010803583388763131099272568588684454321063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33744248835774478324069014075965837252035189580763455257342125145280570015147175021141200959119352288359508815294798203818391858041900098996226436251384978296052645888 rfl
  have hInt13 : (66608634594324725805386211700015949951216616911690121061732054315183885732780382681297334506772621403882824180232656383457619010803583388763131099272568588684454321063 : Int) * 1099511627776 < ((1666617071538 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10199239742032981070488500679044530323729061461843927708423726494195951852082931965833545419785333911919992469818877211283312537106081404635598869348615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G002082F01AtanPositive.lo) = N3.frac (1666617071538) 1099511627776 := root129_rdn_cert (1666617071538 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1666617071540 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66608634594364692465468769281108258796429353983038345535537386301946716589566094768835503502491021856854078251701791439086534087919784403932085437074805574144507978841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33744567742109987461565117834934832002656280659297718005256513704023080736288265047080111141653965945176132287513850641619433552534570212118159387946226466087675887615 rfl
  have hInt17 : (66608634594364692465468769281108258796429353983038345535537386301946716589566094768835503502491021856854078251701791439086534087919784403932085437074805574144507978841 : Int) * 1099511627776 ≤ (1666617071540 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10198920835697471932992396920075535573107970383309664960509337935453441130941841939894635237250720255103368997599824773482270842613411291513665917653773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G002082F01AtanPositive.hi) = N3.frac (1666617071540) 1099511627776 := root129_rup_cert (1666617071540 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082F01AtanValue.lo = N3.frac (833308535769) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G002082F01AtanValue.hi = N3.frac (416654267885) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666617071538 : Int) * 549755813888 = (833308535769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082F01AtanPositive.lo) = q11EdgeS003G002082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666617071540 : Int) * 274877906944 = (416654267885 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082F01AtanPositive.hi) = q11EdgeS003G002082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082F01 : EV := ⟨⟨((1886790960881 : Rat) / 1099511627776), ((943395480443 : Rat) / 549755813888)⟩, ⟨((1493525224825 : Rat) / 1099511627776), ((746762612413 : Rat) / 549755813888)⟩, ⟨((833308535769 : Rat) / 549755813888), ((416654267885 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G002082F01AtU_exact : edge q11EdgeS003G002082F01U q11EdgeS003G002082Y = q11EdgeS003G002082F01 := by
  refine q11Edge082_exact q11EdgeS003G002082F01U q11EdgeS003G002082Y q11EdgeS003G002082F01LogArgument q11EdgeS003G002082F01AtanArgument q11EdgeS003G002082F01LogValue q11EdgeS003G002082F01AtanValue q11EdgeS003G002082F01
    q11EdgeS003G002082F01LogArgument_exact q11EdgeS003G002082F01AtanArgument_exact q11EdgeS003G002082F01LogValue_exact q11EdgeS003G002082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082F01U = N3.frac (19591931154451086055909) (5044400025523104205000) := rfl
  have hBridge5 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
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
  have hInt17 : 0 < (5044400025523104205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5044400025523104204999 rfl
  have hInt18 : (0 : Int) * 5044400025523104205000 ≤ (19591931154451086055909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19591931154451086055909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082F01LogValue.lo = N3.frac (1493525224825) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G002082F01LogValue.hi = N3.frac (746762612413) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1493525224825 : Int) * (1099511627776 : Int) = (1493525224825 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.lo) = N3.frac (1493525224825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (746762612413 : Int) * (549755813888 : Int) = (746762612413 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.hi) = N3.frac (746762612413) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082F01AtanValue.lo = N3.frac (833308535769) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G002082F01AtanValue.hi = N3.frac (416654267885) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1493525224825 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (394013597049 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.lo) - (1 : Rat)) = N3.frac (394013597049) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19591931154451086055909 : Int) * (394013597049 : Int) * (5546376483216204250336020398080000 : Int) = (7719487267301639604013351411412541 : Int) * 5044400025523104205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.lo) - (1 : Rat))) = N3.frac (7719487267301639604013351411412541) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (833308535769 : Int) * (4333106627512659570575015936 : Int) = (1404875862441369132865546875 : Int) * 1008880005104620841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082F01AtanValue.lo) = N3.frac (1404875862441369132865546875) (4333106627512659570575015936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5546376483216204250336020398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7719487267301639604013351411412541 : Int) * 4333106627512659570575015936 + (1404875862441369132865546875 : Int) * 5546376483216204250336020398080000) * (5546376483216204250336020398080000 : Int) = (9517728371226592094081251411412541 : Int) * 5546376483216204250336020398080000 * 4333106627512659570575015936 := rfl
  have hBridge57 : ((q11EdgeS003G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F01AtanValue.lo)) = N3.frac (9517728371226592094081251411412541) (5546376483216204250336020398080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((746762612413 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (197006798525 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.hi) - (1 : Rat)) = N3.frac (197006798525) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110927529664324085006720407961600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19591931154451086055909 : Int) * (197006798525 : Int) * (110927529664324085006720407961600 : Int) = (154389745346424630703356049949369 : Int) * 5044400025523104205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.hi) - (1 : Rat))) = N3.frac (154389745346424630703356049949369) (110927529664324085006720407961600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166553313756329785287507968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (416654267885 : Int) * (2166553313756329785287507968 : Int) = (702437931221527517033984375 : Int) * 1008880005104620841 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082F01AtanValue.hi) = N3.frac (702437931221527517033984375) (2166553313756329785287507968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110927529664324085006720407961600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166553313756329785287507968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110927529664324085006720407961600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((154389745346424630703356049949369 : Int) * 2166553313756329785287507968 + (702437931221527517033984375 : Int) * 110927529664324085006720407961600) * (110927529664324085006720407961600 : Int) = (190354567424966839575496049949369 : Int) * 110927529664324085006720407961600 * 2166553313756329785287507968 := rfl
  have hBridge77 : ((q11EdgeS003G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F01AtanValue.hi)) = N3.frac (190354567424966839575496049949369) (110927529664324085006720407961600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5546376483216204250336020398080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1886790960881 : Int) * 5546376483216204250336020398080000 ≤ (9517728371226592094081251411412541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1883888339393080546321090861858816 rfl
  have hInt80 : (9517728371226592094081251411412541 : Int) * 1099511627776 < ((1886790960881 : Int)+1) * 5546376483216204250336020398080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3662488143823123704014929536221183 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F01AtanValue.lo))) = N3.frac (1886790960881) 1099511627776 := root129_rdn_cert (1886790960881 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110927529664324085006720407961600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1886790960886 : Int)-1) * 110927529664324085006720407961600 < (190354567424966839575496049949369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72252670597498502082443392057343 rfl
  have hInt84 : (190354567424966839575496049949369 : Int) * 1099511627776 ≤ (1886790960886 : Int) * 110927529664324085006720407961600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38674859066825582924277015904256 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F01AtanValue.hi))) = N3.frac (1886790960886) 1099511627776 := root129_rup_cert (1886790960886 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082F01.g.lo = N3.frac (1886790960881) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1886790960881 : Int) * 1099511627776 = (1886790960881 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F01AtanValue.lo))) = q11EdgeS003G002082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082F01.g.hi = N3.frac (943395480443) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1886790960886 : Int) * 549755813888 = (943395480443 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082F01AtanValue.hi))) = q11EdgeS003G002082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082F01.l.lo = N3.frac (1493525224825) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1493525224825 : Int) * 1099511627776 = (1493525224825 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.lo) = q11EdgeS003G002082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082F01.l.hi = N3.frac (746762612413) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (746762612413 : Int) * 549755813888 = (746762612413 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082F01LogValue.hi) = q11EdgeS003G002082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082F01.a.lo = N3.frac (833308535769) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (833308535769 : Int) * 549755813888 = (833308535769 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G002082F01AtanValue.lo = q11EdgeS003G002082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082F01.a.hi = N3.frac (416654267885) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (416654267885 : Int) * 274877906944 = (416654267885 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G002082F01AtanValue.hi = q11EdgeS003G002082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082F01_exact : edge (q11EdgeS003G002082X + frequencyEdge 1) q11EdgeS003G002082Y = q11EdgeS003G002082F01 := by
  rw [q11EdgeS003G002082F01U_exact]
  exact q11EdgeS003G002082F01AtU_exact

end Li2Lean.P0.Q11Data
end
