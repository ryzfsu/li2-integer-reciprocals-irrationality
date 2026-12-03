/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G032.Coordinates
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
def q11EdgeS004G032082P05U : Rat := ((192149899655433262597 : Rat) / 202222834904961702500)
def q11EdgeS004G032082P05LogArgument : Rat := ((74591293863391456860639879624547959184409 : Rat) / 40894074956999397100985452991698506250000)
def q11EdgeS004G032082P05AtanArgument : Rat := ((192149899655433262597 : Rat) / 194086861806250000000)
theorem q11EdgeS004G032082P05U_exact : q11EdgeS004G032082X - pinnedEdge 5 = q11EdgeS004G032082P05U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 32 - (28 : Int) * 404445669809923405000) * (202222834904961702500 : Int) = (192149899655433262597 : Int) * 404445669809923405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G032082X - pinnedEdge 5) = N3.frac (192149899655433262597) (202222834904961702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082P05U = N3.frac (192149899655433262597) (202222834904961702500) := rfl
  have hInt9 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192149899655433262597 : Int) * 202222834904961702500 = (192149899655433262597 : Int) * 202222834904961702500 := rfl
  have hBridge12 : (q11EdgeS004G032082X - pinnedEdge 5) = q11EdgeS004G032082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082P05LogArgument_exact : q11EdgeS004G032082P05U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082P05LogArgument := by
  have hBridge1 : q11EdgeS004G032082P05U = N3.frac (192149899655433262597) (202222834904961702500) := rfl
  have hInt2 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192149899655433262597 : Int) * (192149899655433262597 : Int) * (40894074956999397100985452991698506250000 : Int) = (36921583937593071848100817124547959184409 : Int) * 202222834904961702500 * 202222834904961702500 := rfl
  have hBridge6 : (q11EdgeS004G032082P05U * q11EdgeS004G032082P05U) = N3.frac (36921583937593071848100817124547959184409) (40894074956999397100985452991698506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05U ^ 2) = (q11EdgeS004G032082P05U * q11EdgeS004G032082P05U) := pow_two q11EdgeS004G032082P05U
  have hBridge8 : (q11EdgeS004G032082P05U ^ 2) = N3.frac (36921583937593071848100817124547959184409) (40894074956999397100985452991698506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt10 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77634744722500000 : Int) * (77634744722500000 : Int) * (6543051993119903536157672478671761 : Int) = (6027153588127741602006250000000000 : Int) * 80889133961984681 * 80889133961984681 := rfl
  have hBridge14 : (q11EdgeS004G032082Y * q11EdgeS004G032082Y) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G032082Y ^ 2) = (q11EdgeS004G032082Y * q11EdgeS004G032082Y) := pow_two q11EdgeS004G032082Y
  have hBridge16 : (q11EdgeS004G032082Y ^ 2) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := hBridge15.trans hBridge14
  have hInt17 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((36921583937593071848100817124547959184409 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 40894074956999397100985452991698506250000) * (40894074956999397100985452991698506250000 : Int) = (74591293863391456860639879624547959184409 : Int) * 40894074956999397100985452991698506250000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082P05U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (74591293863391456860639879624547959184409) (40894074956999397100985452991698506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082P05LogArgument = N3.frac (74591293863391456860639879624547959184409) (40894074956999397100985452991698506250000) := rfl
  have hInt23 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74591293863391456860639879624547959184409 : Int) * 40894074956999397100985452991698506250000 = (74591293863391456860639879624547959184409 : Int) * 40894074956999397100985452991698506250000 := rfl
  have hBridge26 : ((q11EdgeS004G032082P05U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082P05AtanArgument_exact : q11EdgeS004G032082P05U / q11EdgeS004G032082Y = q11EdgeS004G032082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G032082P05U = N3.frac (192149899655433262597) (202222834904961702500) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (192149899655433262597 : Int) * 80889133961984681 * (194086861806250000000 : Int) = (192149899655433262597 : Int) * 202222834904961702500 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082P05U / q11EdgeS004G032082Y) = N3.frac (192149899655433262597) (194086861806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082P05AtanArgument = N3.frac (192149899655433262597) (194086861806250000000) := rfl
  have hInt10 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192149899655433262597 : Int) * 194086861806250000000 = (192149899655433262597 : Int) * 194086861806250000000 := rfl
  have hBridge13 : (q11EdgeS004G032082P05U / q11EdgeS004G032082Y) = q11EdgeS004G032082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082P05LogK : Int := 1
def q11EdgeS004G032082P05LogDown : Rat := ((501380670793 : Rat) / 549755813888)
def q11EdgeS004G032082P05LogUp : Rat := ((1002761341587 : Rat) / 1099511627776)
def q11EdgeS004G032082P05LogY : Rat := ((-48375143095 : Rat) / 1051136484681)
theorem q11EdgeS004G032082P05LogK_exact : logRed q11EdgeS004G032082P05LogArgument = q11EdgeS004G032082P05LogK := by
  have hBridge1 : q11EdgeS004G032082P05LogArgument = N3.frac (74591293863391456860639879624547959184409) (40894074956999397100985452991698506250000) := rfl
  have hInt2 : (40894074956999397100985452991698506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12155599554555304317728028422674541436489 : Int) * 74591293863391456860639879624547959184409 + (-22171962549903690316753623132927874508594 : Int) * 40894074956999397100985452991698506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082P05LogArgument.num = (74591293863391456860639879624547959184409 : Int) ∧ q11EdgeS004G032082P05LogArgument.den = (40894074956999397100985452991698506250000 : Nat) := N3.canonical hInt2 (12155599554555304317728028422674541436489) (-22171962549903690316753623132927874508594) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 74591293863391456860639879624547959184409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74591293863391456860639879624547959184409 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74591293863391456860639879624547959184409 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40894074956999397100985452991698506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40894074956999397100985452991698506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40894074956999397100985452991698506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (81788149913998794201970905983397012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74591293863391456860639879624547959184409 : Int) * 1 * (81788149913998794201970905983397012500000 : Int) = (74591293863391456860639879624547959184409 : Int) * 40894074956999397100985452991698506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082P05LogArgument / pow2z (1 : Int)) = N3.frac (74591293863391456860639879624547959184409) (81788149913998794201970905983397012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (81788149913998794201970905983397012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81788149913998794201970905983397012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (74591293863391456860639879624547959184409 : Int) * 3 ≤ (4 : Int) * 81788149913998794201970905983397012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103378718065820806225963985059944172446773 rfl
  have hBridge42 : (q11EdgeS004G032082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (81788149913998794201970905983397012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81788149913998794201970905983397012499999 rfl
  have hInt45 : (2 : Int) * 81788149913998794201970905983397012500000 ≤ (74591293863391456860639879624547959184409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60197581762176782177977826906849852553227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G032082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G032082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74591293863391456860639879624547959184409 : Int) - (Nat.log2 40894074956999397100985452991698506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G032082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G032082P05LogDown_exact : rdn (q11EdgeS004G032082P05LogArgument / pow2z q11EdgeS004G032082P05LogK) = q11EdgeS004G032082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G032082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P05LogArgument = N3.frac (74591293863391456860639879624547959184409) (40894074956999397100985452991698506250000) := rfl
  have hInt10 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81788149913998794201970905983397012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74591293863391456860639879624547959184409 : Int) * 1 * (81788149913998794201970905983397012500000 : Int) = (74591293863391456860639879624547959184409 : Int) * 40894074956999397100985452991698506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P05LogArgument / pow2z q11EdgeS004G032082P05LogK) = N3.frac (74591293863391456860639879624547959184409) (81788149913998794201970905983397012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81788149913998794201970905983397012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1002761341586 : Int) * 81788149913998794201970905983397012500000 ≤ (74591293863391456860639879624547959184409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57179112779572901676359434863937125544384 rfl
  have hInt18 : (74591293863391456860639879624547959184409 : Int) * 1099511627776 < ((1002761341586 : Int)+1) * 81788149913998794201970905983397012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24609037134425892525611471119459886955615 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082P05LogArgument / pow2z q11EdgeS004G032082P05LogK)) = N3.frac (1002761341586) 1099511627776 := root129_rdn_cert (1002761341586 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P05LogDown = N3.frac (501380670793) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1002761341586 : Int) * 549755813888 = (501380670793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082P05LogArgument / pow2z q11EdgeS004G032082P05LogK)) = q11EdgeS004G032082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P05LogUp_exact : rup (q11EdgeS004G032082P05LogArgument / pow2z q11EdgeS004G032082P05LogK) = q11EdgeS004G032082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G032082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P05LogArgument = N3.frac (74591293863391456860639879624547959184409) (40894074956999397100985452991698506250000) := rfl
  have hInt10 : (40894074956999397100985452991698506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81788149913998794201970905983397012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74591293863391456860639879624547959184409 : Int) * 1 * (81788149913998794201970905983397012500000 : Int) = (74591293863391456860639879624547959184409 : Int) * 40894074956999397100985452991698506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P05LogArgument / pow2z q11EdgeS004G032082P05LogK) = N3.frac (74591293863391456860639879624547959184409) (81788149913998794201970905983397012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (81788149913998794201970905983397012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1002761341587 : Int)-1) * 81788149913998794201970905983397012500000 < (74591293863391456860639879624547959184409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57179112779572901676359434863937125544383 rfl
  have hInt18 : (74591293863391456860639879624547959184409 : Int) * 1099511627776 ≤ (1002761341587 : Int) * 81788149913998794201970905983397012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24609037134425892525611471119459886955616 rfl
  have hBridge19 : (rup (q11EdgeS004G032082P05LogArgument / pow2z q11EdgeS004G032082P05LogK)) = N3.frac (1002761341587) 1099511627776 := root129_rup_cert (1002761341587 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P05LogUp = N3.frac (1002761341587) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1002761341587 : Int) * 1099511627776 = (1002761341587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082P05LogArgument / pow2z q11EdgeS004G032082P05LogK)) = q11EdgeS004G032082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P05LogY_exact : logCoordinate q11EdgeS004G032082P05LogDown = q11EdgeS004G032082P05LogY := by
  have hBridge1 : q11EdgeS004G032082P05LogDown = N3.frac (501380670793) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((501380670793 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-48375143095 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082P05LogDown - (1 : Rat)) = N3.frac (-48375143095) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((501380670793 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1051136484681 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082P05LogDown + (1 : Rat)) = N3.frac (1051136484681) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-48375143095 : Int) * 549755813888 * (1051136484681 : Int) = (-48375143095 : Int) * 549755813888 * (1051136484681 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082P05LogDown - (1 : Rat)) / (q11EdgeS004G032082P05LogDown + (1 : Rat))) = N3.frac (-48375143095) (1051136484681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082P05LogDown = ((q11EdgeS004G032082P05LogDown - (1 : Rat)) / (q11EdgeS004G032082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082P05LogDown = N3.frac (-48375143095) (1051136484681) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt23 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-48375143095 : Int) * 1051136484681 = (-48375143095 : Int) * 1051136484681 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082P05LogDown = q11EdgeS004G032082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082P05LogH0 : Rat := ((14097633492064025715885774382474489615108585928842698584641223303631820407349899541746378828420176006278001696101787413628 : Rat) / 14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853)
def q11EdgeS004G032082P05LogH1 : Rat := ((4255516047467392414916406193501669044411685983000261999050944023978608067830649080268255122323031 : Rat) / 12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373)
def q11EdgeS004G032082P05LogH2 : Rat := ((11557409235630362806162319473499148835244867208524457268051222506264777568 : Rat) / 57699610792562385822182598779611459023273648412937619509733542131498263465)
def q11EdgeS004G032082P05LogH3 : Rat := ((1494523318531870728329455362672729136010435878559 : Rat) / 10444427946081514538775917050685294900654750751813)
def q11EdgeS004G032082P05LogH4 : Rat := ((150306523381827001975316 : Rat) / 1350418555966981291598819)
def q11EdgeS004G032082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P05LogP1 : Rat := ((2340154469461726179025 : Rat) / 1104887909427530147671761)
def q11EdgeS004G032082P05LogP2 : Rat := ((5476322940941693123812486689847026349950625 : Rat) / 1220777292399138062973808486443735767608996841121)
def q11EdgeS004G032082P05LogP3 : Rat := ((12815441606460487898744319746620591359084450761414319578660640625 : Rat) / 1348822070475484343895177633809099042102500871990749546980784101775284081)
def q11EdgeS004G032082P05LogP4 : Rat := ((29990112953484274913635948175543590368414243002350167894955480876971928647939937890625 : Rat) / 1490297197637370631461893975329288830515419857997411502797947234121192755773685302109356516536641)
def q11EdgeS004G032082P05LogP5 : Rat := ((70181496867758235322910204978346517725926609138339423372143378247494919770831478025126768913059099619140625 : Rat) / 1646611355123261158234658302125739611337656225036730854471192993639394557345863617303385553645532410194270500521397494801)
def q11EdgeS004G032082P05LogP6 : Rat := ((164235543568598570789466989978907767674746342033107766258224486301774167219178869230260649559160560386319062024355758535400390625 : Rat) / 1819320977801772454196656079393609457568795843654867001569673633476085055858295338614784212373102490662368257227567550838705254407457768252014561)
theorem q11EdgeS004G032082P05LogH6_exact : hsum (q11EdgeS004G032082P05LogY ^ 2) 6 0 = q11EdgeS004G032082P05LogH6 := by
  have hBridge1 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt2 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge6 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge8 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082P05LogH5_exact : hsum (q11EdgeS004G032082P05LogY ^ 2) 5 1 = q11EdgeS004G032082P05LogH5 := by
  have hBridge1 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt2 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge6 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge8 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2340154469461726179025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1104887909427530147671761 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH6)) = q11EdgeS004G032082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P05LogY ^ 2) 5 0 q11EdgeS004G032082P05LogH6 q11EdgeS004G032082P05LogH5 q11EdgeS004G032082P05LogH6_exact hBridge32
theorem q11EdgeS004G032082P05LogH4_exact : hsum (q11EdgeS004G032082P05LogY ^ 2) 4 2 = q11EdgeS004G032082P05LogH4 := by
  have hBridge1 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt2 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge6 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge8 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P05LogH4 = N3.frac (150306523381827001975316) (1350418555966981291598819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12153767003702831624389371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2340154469461726179025 : Int) * (1 : Int) * (12153767003702831624389371 : Int) = (2340154469461726179025 : Int) * 1104887909427530147671761 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH5) = N3.frac (2340154469461726179025) (12153767003702831624389371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12153767003702831624389371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1350418555966981291598819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12153767003702831624389371 + (2340154469461726179025 : Int) * 9) * (1350418555966981291598819 : Int) = (150306523381827001975316 : Int) * 9 * 12153767003702831624389371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH5)) = N3.frac (150306523381827001975316) (1350418555966981291598819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1350418555966981291598819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1350418555966981291598819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150306523381827001975316 : Int) * 1350418555966981291598819 = (150306523381827001975316 : Int) * 1350418555966981291598819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH5)) = q11EdgeS004G032082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P05LogY ^ 2) 4 1 q11EdgeS004G032082P05LogH5 q11EdgeS004G032082P05LogH4 q11EdgeS004G032082P05LogH5_exact hBridge32
theorem q11EdgeS004G032082P05LogH3_exact : hsum (q11EdgeS004G032082P05LogY ^ 2) 3 3 = q11EdgeS004G032082P05LogH3 := by
  have hBridge1 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt2 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge6 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge8 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P05LogH3 = N3.frac (1494523318531870728329455362672729136010435878559) (10444427946081514538775917050685294900654750751813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P05LogH4 = N3.frac (150306523381827001975316) (1350418555966981291598819) := rfl
  have hInt19 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1350418555966981291598819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1492061135154502076967988150097899271522107250259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2340154469461726179025 : Int) * (150306523381827001975316 : Int) * (1492061135154502076967988150097899271522107250259 : Int) = (351740482481235908781030367832837784046946900 : Int) * 1104887909427530147671761 * 1350418555966981291598819 := rfl
  have hBridge23 : ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH4) = N3.frac (351740482481235908781030367832837784046946900) (1492061135154502076967988150097899271522107250259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1492061135154502076967988150097899271522107250259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10444427946081514538775917050685294900654750751813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1492061135154502076967988150097899271522107250259 + (351740482481235908781030367832837784046946900 : Int) * 7) * (10444427946081514538775917050685294900654750751813 : Int) = (1494523318531870728329455362672729136010435878559 : Int) * 7 * 1492061135154502076967988150097899271522107250259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH4)) = N3.frac (1494523318531870728329455362672729136010435878559) (10444427946081514538775917050685294900654750751813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10444427946081514538775917050685294900654750751813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10444427946081514538775917050685294900654750751813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1494523318531870728329455362672729136010435878559 : Int) * 10444427946081514538775917050685294900654750751813 = (1494523318531870728329455362672729136010435878559 : Int) * 10444427946081514538775917050685294900654750751813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH4)) = q11EdgeS004G032082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P05LogY ^ 2) 3 2 q11EdgeS004G032082P05LogH4 q11EdgeS004G032082P05LogH3 q11EdgeS004G032082P05LogH4_exact hBridge32
theorem q11EdgeS004G032082P05LogH2_exact : hsum (q11EdgeS004G032082P05LogY ^ 2) 2 4 = q11EdgeS004G032082P05LogH2 := by
  have hBridge1 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt2 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge6 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge8 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P05LogH2 = N3.frac (11557409235630362806162319473499148835244867208524457268051222506264777568) (57699610792562385822182598779611459023273648412937619509733542131498263465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P05LogH3 = N3.frac (1494523318531870728329455362672729136010435878559) (10444427946081514538775917050685294900654750751813) := rfl
  have hInt19 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10444427946081514538775917050685294900654750751813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11539922158512477164436519755922291804654729682587523901946708426299652693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2340154469461726179025 : Int) * (1494523318531870728329455362672729136010435878559 : Int) * (11539922158512477164436519755922291804654729682587523901946708426299652693 : Int) = (3497415423577128345159943515371406118027505187386673220902815993024975 : Int) * 1104887909427530147671761 * 10444427946081514538775917050685294900654750751813 := rfl
  have hBridge23 : ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH3) = N3.frac (3497415423577128345159943515371406118027505187386673220902815993024975) (11539922158512477164436519755922291804654729682587523901946708426299652693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11539922158512477164436519755922291804654729682587523901946708426299652693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57699610792562385822182598779611459023273648412937619509733542131498263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11539922158512477164436519755922291804654729682587523901946708426299652693 + (3497415423577128345159943515371406118027505187386673220902815993024975 : Int) * 5) * (57699610792562385822182598779611459023273648412937619509733542131498263465 : Int) = (11557409235630362806162319473499148835244867208524457268051222506264777568 : Int) * 5 * 11539922158512477164436519755922291804654729682587523901946708426299652693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH3)) = N3.frac (11557409235630362806162319473499148835244867208524457268051222506264777568) (57699610792562385822182598779611459023273648412937619509733542131498263465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57699610792562385822182598779611459023273648412937619509733542131498263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57699610792562385822182598779611459023273648412937619509733542131498263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11557409235630362806162319473499148835244867208524457268051222506264777568 : Int) * 57699610792562385822182598779611459023273648412937619509733542131498263465 = (11557409235630362806162319473499148835244867208524457268051222506264777568 : Int) * 57699610792562385822182598779611459023273648412937619509733542131498263465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH3)) = q11EdgeS004G032082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P05LogY ^ 2) 2 3 q11EdgeS004G032082P05LogH3 q11EdgeS004G032082P05LogH2 q11EdgeS004G032082P05LogH3_exact hBridge32
theorem q11EdgeS004G032082P05LogH1_exact : hsum (q11EdgeS004G032082P05LogY ^ 2) 1 5 = q11EdgeS004G032082P05LogH1 := by
  have hBridge1 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt2 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge6 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge8 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P05LogH1 = N3.frac (4255516047467392414916406193501669044411685983000261999050944023978608067830649080268255122323031) (12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P05LogH2 = N3.frac (11557409235630362806162319473499148835244867208524457268051222506264777568) (57699610792562385822182598779611459023273648412937619509733542131498263465) := rfl
  have hInt19 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57699610792562385822182598779611459023273648412937619509733542131498263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2340154469461726179025 : Int) * (11557409235630362806162319473499148835244867208524457268051222506264777568 : Int) * (12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 : Int) = (5409224575631725191745597192215712941784906489125491071613022966317616179768774252682834422240 : Int) * 1104887909427530147671761 * 57699610792562385822182598779611459023273648412937619509733542131498263465 := rfl
  have hBridge23 : ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH2) = N3.frac (5409224575631725191745597192215712941784906489125491071613022966317616179768774252682834422240) (12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 + (5409224575631725191745597192215712941784906489125491071613022966317616179768774252682834422240 : Int) * 3) * (12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 : Int) = (4255516047467392414916406193501669044411685983000261999050944023978608067830649080268255122323031 : Int) * 3 * 12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH2)) = N3.frac (4255516047467392414916406193501669044411685983000261999050944023978608067830649080268255122323031) (12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4255516047467392414916406193501669044411685983000261999050944023978608067830649080268255122323031 : Int) * 12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 = (4255516047467392414916406193501669044411685983000261999050944023978608067830649080268255122323031 : Int) * 12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH2)) = q11EdgeS004G032082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P05LogY ^ 2) 1 4 q11EdgeS004G032082P05LogH2 q11EdgeS004G032082P05LogH1 q11EdgeS004G032082P05LogH2_exact hBridge32
theorem q11EdgeS004G032082P05LogH0_exact : hsum (q11EdgeS004G032082P05LogY ^ 2) 0 6 = q11EdgeS004G032082P05LogH0 := by
  have hBridge1 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt2 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge6 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge8 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P05LogH0 = N3.frac (14097633492064025715885774382474489615108585928842698584641223303631820407349899541746378828420176006278001696101787413628) (14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P05LogH1 = N3.frac (4255516047467392414916406193501669044411685983000261999050944023978608067830649080268255122323031) (12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373) := rfl
  have hInt19 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2340154469461726179025 : Int) * (4255516047467392414916406193501669044411685983000261999050944023978608067830649080268255122323031 : Int) * (14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 : Int) = (9958564898346917655920019843161829219749336861779051943238802494778083390844149261857980563954274615909636085386624775 : Int) * 1104887909427530147671761 * 12750320468675282069173981788928359994409703229533409523937993003036871354952640918046716863702373 := rfl
  have hBridge23 : ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH1) = N3.frac (9958564898346917655920019843161829219749336861779051943238802494778083390844149261857980563954274615909636085386624775) (14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 + (9958564898346917655920019843161829219749336861779051943238802494778083390844149261857980563954274615909636085386624775 : Int) * 1) * (14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 : Int) = (14097633492064025715885774382474489615108585928842698584641223303631820407349899541746378828420176006278001696101787413628 : Int) * 1 * 14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH1)) = N3.frac (14097633492064025715885774382474489615108585928842698584641223303631820407349899541746378828420176006278001696101787413628) (14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14097633492064025715885774382474489615108585928842698584641223303631820407349899541746378828420176006278001696101787413628 : Int) * 14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 = (14097633492064025715885774382474489615108585928842698584641223303631820407349899541746378828420176006278001696101787413628 : Int) * 14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P05LogY ^ 2) * q11EdgeS004G032082P05LogH1)) = q11EdgeS004G032082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P05LogY ^ 2) 0 5 q11EdgeS004G032082P05LogH1 q11EdgeS004G032082P05LogH0 q11EdgeS004G032082P05LogH1_exact hBridge32
theorem q11EdgeS004G032082P05LogP0_exact : (q11EdgeS004G032082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P05LogP0 := by
  have hBridge1 : q11EdgeS004G032082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082P05LogP1_exact : (q11EdgeS004G032082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P05LogP1 := by
  have hBridge1 : q11EdgeS004G032082P05LogP1 = N3.frac (2340154469461726179025) (1104887909427530147671761) := rfl
  have hBridge2 : q11EdgeS004G032082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt4 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge8 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge10 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2340154469461726179025 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1 * 1104887909427530147671761 := rfl
  have hBridge15 : (q11EdgeS004G032082P05LogP0 * (q11EdgeS004G032082P05LogY ^ 2)) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2340154469461726179025 : Int) * 1104887909427530147671761 = (2340154469461726179025 : Int) * 1104887909427530147671761 := rfl
  have hBridge19 : (q11EdgeS004G032082P05LogP0 * (q11EdgeS004G032082P05LogY ^ 2)) = q11EdgeS004G032082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P05LogY ^ 2) 0 q11EdgeS004G032082P05LogP0 q11EdgeS004G032082P05LogP1 q11EdgeS004G032082P05LogP0_exact hBridge19
theorem q11EdgeS004G032082P05LogP2_exact : (q11EdgeS004G032082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P05LogP2 := by
  have hBridge1 : q11EdgeS004G032082P05LogP2 = N3.frac (5476322940941693123812486689847026349950625) (1220777292399138062973808486443735767608996841121) := rfl
  have hBridge2 : q11EdgeS004G032082P05LogP1 = N3.frac (2340154469461726179025) (1104887909427530147671761) := rfl
  have hBridge3 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt4 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge8 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge10 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge9.trans hBridge8
  have hInt11 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1220777292399138062973808486443735767608996841121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2340154469461726179025 : Int) * (2340154469461726179025 : Int) * (1220777292399138062973808486443735767608996841121 : Int) = (5476322940941693123812486689847026349950625 : Int) * 1104887909427530147671761 * 1104887909427530147671761 := rfl
  have hBridge15 : (q11EdgeS004G032082P05LogP1 * (q11EdgeS004G032082P05LogY ^ 2)) = N3.frac (5476322940941693123812486689847026349950625) (1220777292399138062973808486443735767608996841121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1220777292399138062973808486443735767608996841121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1220777292399138062973808486443735767608996841121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5476322940941693123812486689847026349950625 : Int) * 1220777292399138062973808486443735767608996841121 = (5476322940941693123812486689847026349950625 : Int) * 1220777292399138062973808486443735767608996841121 := rfl
  have hBridge19 : (q11EdgeS004G032082P05LogP1 * (q11EdgeS004G032082P05LogY ^ 2)) = q11EdgeS004G032082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P05LogY ^ 2) 1 q11EdgeS004G032082P05LogP1 q11EdgeS004G032082P05LogP2 q11EdgeS004G032082P05LogP1_exact hBridge19
theorem q11EdgeS004G032082P05LogP3_exact : (q11EdgeS004G032082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P05LogP3 := by
  have hBridge1 : q11EdgeS004G032082P05LogP3 = N3.frac (12815441606460487898744319746620591359084450761414319578660640625) (1348822070475484343895177633809099042102500871990749546980784101775284081) := rfl
  have hBridge2 : q11EdgeS004G032082P05LogP2 = N3.frac (5476322940941693123812486689847026349950625) (1220777292399138062973808486443735767608996841121) := rfl
  have hBridge3 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt4 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge8 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge10 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge9.trans hBridge8
  have hInt11 : (1220777292399138062973808486443735767608996841121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1348822070475484343895177633809099042102500871990749546980784101775284081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5476322940941693123812486689847026349950625 : Int) * (2340154469461726179025 : Int) * (1348822070475484343895177633809099042102500871990749546980784101775284081 : Int) = (12815441606460487898744319746620591359084450761414319578660640625 : Int) * 1220777292399138062973808486443735767608996841121 * 1104887909427530147671761 := rfl
  have hBridge15 : (q11EdgeS004G032082P05LogP2 * (q11EdgeS004G032082P05LogY ^ 2)) = N3.frac (12815441606460487898744319746620591359084450761414319578660640625) (1348822070475484343895177633809099042102500871990749546980784101775284081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1348822070475484343895177633809099042102500871990749546980784101775284081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1348822070475484343895177633809099042102500871990749546980784101775284081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12815441606460487898744319746620591359084450761414319578660640625 : Int) * 1348822070475484343895177633809099042102500871990749546980784101775284081 = (12815441606460487898744319746620591359084450761414319578660640625 : Int) * 1348822070475484343895177633809099042102500871990749546980784101775284081 := rfl
  have hBridge19 : (q11EdgeS004G032082P05LogP2 * (q11EdgeS004G032082P05LogY ^ 2)) = q11EdgeS004G032082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P05LogY ^ 2) 2 q11EdgeS004G032082P05LogP2 q11EdgeS004G032082P05LogP3 q11EdgeS004G032082P05LogP2_exact hBridge19
theorem q11EdgeS004G032082P05LogP4_exact : (q11EdgeS004G032082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P05LogP4 := by
  have hBridge1 : q11EdgeS004G032082P05LogP4 = N3.frac (29990112953484274913635948175543590368414243002350167894955480876971928647939937890625) (1490297197637370631461893975329288830515419857997411502797947234121192755773685302109356516536641) := rfl
  have hBridge2 : q11EdgeS004G032082P05LogP3 = N3.frac (12815441606460487898744319746620591359084450761414319578660640625) (1348822070475484343895177633809099042102500871990749546980784101775284081) := rfl
  have hBridge3 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt4 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge8 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge10 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge9.trans hBridge8
  have hInt11 : (1348822070475484343895177633809099042102500871990749546980784101775284081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1490297197637370631461893975329288830515419857997411502797947234121192755773685302109356516536641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12815441606460487898744319746620591359084450761414319578660640625 : Int) * (2340154469461726179025 : Int) * (1490297197637370631461893975329288830515419857997411502797947234121192755773685302109356516536641 : Int) = (29990112953484274913635948175543590368414243002350167894955480876971928647939937890625 : Int) * 1348822070475484343895177633809099042102500871990749546980784101775284081 * 1104887909427530147671761 := rfl
  have hBridge15 : (q11EdgeS004G032082P05LogP3 * (q11EdgeS004G032082P05LogY ^ 2)) = N3.frac (29990112953484274913635948175543590368414243002350167894955480876971928647939937890625) (1490297197637370631461893975329288830515419857997411502797947234121192755773685302109356516536641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1490297197637370631461893975329288830515419857997411502797947234121192755773685302109356516536641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1490297197637370631461893975329288830515419857997411502797947234121192755773685302109356516536641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29990112953484274913635948175543590368414243002350167894955480876971928647939937890625 : Int) * 1490297197637370631461893975329288830515419857997411502797947234121192755773685302109356516536641 = (29990112953484274913635948175543590368414243002350167894955480876971928647939937890625 : Int) * 1490297197637370631461893975329288830515419857997411502797947234121192755773685302109356516536641 := rfl
  have hBridge19 : (q11EdgeS004G032082P05LogP3 * (q11EdgeS004G032082P05LogY ^ 2)) = q11EdgeS004G032082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P05LogY ^ 2) 3 q11EdgeS004G032082P05LogP3 q11EdgeS004G032082P05LogP4 q11EdgeS004G032082P05LogP3_exact hBridge19
theorem q11EdgeS004G032082P05LogP5_exact : (q11EdgeS004G032082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P05LogP5 := by
  have hBridge1 : q11EdgeS004G032082P05LogP5 = N3.frac (70181496867758235322910204978346517725926609138339423372143378247494919770831478025126768913059099619140625) (1646611355123261158234658302125739611337656225036730854471192993639394557345863617303385553645532410194270500521397494801) := rfl
  have hBridge2 : q11EdgeS004G032082P05LogP4 = N3.frac (29990112953484274913635948175543590368414243002350167894955480876971928647939937890625) (1490297197637370631461893975329288830515419857997411502797947234121192755773685302109356516536641) := rfl
  have hBridge3 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt4 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge8 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge10 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge9.trans hBridge8
  have hInt11 : (1490297197637370631461893975329288830515419857997411502797947234121192755773685302109356516536641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1646611355123261158234658302125739611337656225036730854471192993639394557345863617303385553645532410194270500521397494801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29990112953484274913635948175543590368414243002350167894955480876971928647939937890625 : Int) * (2340154469461726179025 : Int) * (1646611355123261158234658302125739611337656225036730854471192993639394557345863617303385553645532410194270500521397494801 : Int) = (70181496867758235322910204978346517725926609138339423372143378247494919770831478025126768913059099619140625 : Int) * 1490297197637370631461893975329288830515419857997411502797947234121192755773685302109356516536641 * 1104887909427530147671761 := rfl
  have hBridge15 : (q11EdgeS004G032082P05LogP4 * (q11EdgeS004G032082P05LogY ^ 2)) = N3.frac (70181496867758235322910204978346517725926609138339423372143378247494919770831478025126768913059099619140625) (1646611355123261158234658302125739611337656225036730854471192993639394557345863617303385553645532410194270500521397494801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1646611355123261158234658302125739611337656225036730854471192993639394557345863617303385553645532410194270500521397494801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1646611355123261158234658302125739611337656225036730854471192993639394557345863617303385553645532410194270500521397494801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70181496867758235322910204978346517725926609138339423372143378247494919770831478025126768913059099619140625 : Int) * 1646611355123261158234658302125739611337656225036730854471192993639394557345863617303385553645532410194270500521397494801 = (70181496867758235322910204978346517725926609138339423372143378247494919770831478025126768913059099619140625 : Int) * 1646611355123261158234658302125739611337656225036730854471192993639394557345863617303385553645532410194270500521397494801 := rfl
  have hBridge19 : (q11EdgeS004G032082P05LogP4 * (q11EdgeS004G032082P05LogY ^ 2)) = q11EdgeS004G032082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P05LogY ^ 2) 4 q11EdgeS004G032082P05LogP4 q11EdgeS004G032082P05LogP5 q11EdgeS004G032082P05LogP4_exact hBridge19
theorem q11EdgeS004G032082P05LogP6_exact : (q11EdgeS004G032082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P05LogP6 := by
  have hBridge1 : q11EdgeS004G032082P05LogP6 = N3.frac (164235543568598570789466989978907767674746342033107766258224486301774167219178869230260649559160560386319062024355758535400390625) (1819320977801772454196656079393609457568795843654867001569673633476085055858295338614784212373102490662368257227567550838705254407457768252014561) := rfl
  have hBridge2 : q11EdgeS004G032082P05LogP5 = N3.frac (70181496867758235322910204978346517725926609138339423372143378247494919770831478025126768913059099619140625) (1646611355123261158234658302125739611337656225036730854471192993639394557345863617303385553645532410194270500521397494801) := rfl
  have hBridge3 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hInt4 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge8 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge10 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge9.trans hBridge8
  have hInt11 : (1646611355123261158234658302125739611337656225036730854471192993639394557345863617303385553645532410194270500521397494801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1819320977801772454196656079393609457568795843654867001569673633476085055858295338614784212373102490662368257227567550838705254407457768252014561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70181496867758235322910204978346517725926609138339423372143378247494919770831478025126768913059099619140625 : Int) * (2340154469461726179025 : Int) * (1819320977801772454196656079393609457568795843654867001569673633476085055858295338614784212373102490662368257227567550838705254407457768252014561 : Int) = (164235543568598570789466989978907767674746342033107766258224486301774167219178869230260649559160560386319062024355758535400390625 : Int) * 1646611355123261158234658302125739611337656225036730854471192993639394557345863617303385553645532410194270500521397494801 * 1104887909427530147671761 := rfl
  have hBridge15 : (q11EdgeS004G032082P05LogP5 * (q11EdgeS004G032082P05LogY ^ 2)) = N3.frac (164235543568598570789466989978907767674746342033107766258224486301774167219178869230260649559160560386319062024355758535400390625) (1819320977801772454196656079393609457568795843654867001569673633476085055858295338614784212373102490662368257227567550838705254407457768252014561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1819320977801772454196656079393609457568795843654867001569673633476085055858295338614784212373102490662368257227567550838705254407457768252014561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1819320977801772454196656079393609457568795843654867001569673633476085055858295338614784212373102490662368257227567550838705254407457768252014561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164235543568598570789466989978907767674746342033107766258224486301774167219178869230260649559160560386319062024355758535400390625 : Int) * 1819320977801772454196656079393609457568795843654867001569673633476085055858295338614784212373102490662368257227567550838705254407457768252014561 = (164235543568598570789466989978907767674746342033107766258224486301774167219178869230260649559160560386319062024355758535400390625 : Int) * 1819320977801772454196656079393609457568795843654867001569673633476085055858295338614784212373102490662368257227567550838705254407457768252014561 := rfl
  have hBridge19 : (q11EdgeS004G032082P05LogP5 * (q11EdgeS004G032082P05LogY ^ 2)) = q11EdgeS004G032082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P05LogY ^ 2) 5 q11EdgeS004G032082P05LogP5 q11EdgeS004G032082P05LogP6 q11EdgeS004G032082P05LogP5_exact hBridge19
def q11EdgeS004G032082P05LogPositive : QI := ⟨((660848940631 : Rat) / 1099511627776), ((660848940633 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082P05LogPositive_exact : logPos q11EdgeS004G032082P05LogArgument q11EdgeS004G032082P05LogK = q11EdgeS004G032082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082P05LogArgument q11EdgeS004G032082P05LogK q11EdgeS004G032082P05LogDown q11EdgeS004G032082P05LogUp q11EdgeS004G032082P05LogY q11EdgeS004G032082P05LogH0 q11EdgeS004G032082P05LogP6 q11EdgeS004G032082P05LogPositive
    q11EdgeS004G032082P05LogDown_exact q11EdgeS004G032082P05LogUp_exact q11EdgeS004G032082P05LogY_exact q11EdgeS004G032082P05LogH0_exact q11EdgeS004G032082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P05LogDown = N3.frac (501380670793) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G032082P05LogUp = N3.frac (1002761341587) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082P05LogY = N3.frac (-48375143095) (1051136484681) := rfl
  have hBridge7 : q11EdgeS004G032082P05LogH0 = N3.frac (14097633492064025715885774382474489615108585928842698584641223303631820407349899541746378828420176006278001696101787413628) (14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853) := rfl
  have hBridge8 : q11EdgeS004G032082P05LogP6 = N3.frac (164235543568598570789466989978907767674746342033107766258224486301774167219178869230260649559160560386319062024355758535400390625) (1819320977801772454196656079393609457568795843654867001569673633476085055858295338614784212373102490662368257227567550838705254407457768252014561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (501380670793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501380670792 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1051136484681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1051136484680 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-48375143095 : Int) * 1 < (0 : Int) * 1051136484681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48375143094 rfl
  have hBridge16 : q11EdgeS004G032082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G032082P05LogY) = N3.frac (48375143095) (1051136484681) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-48375143095) (1051136484681))
  have hInt18 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-48375143095 : Int) * (14097633492064025715885774382474489615108585928842698584641223303631820407349899541746378828420176006278001696101787413628 : Int) * (14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893 : Int) = (-681975037479461790907734150427088695317969318270869031777973146549037945400892580065856002022904467088783950399576669819524453098660 : Int) * 1051136484681 * 14087674927165678798229854362631327785888836591980919532697984501137042323959055392484520847856221731662092060016400788853 := rfl
  have hBridge22 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogH0) = N3.frac (-681975037479461790907734150427088695317969318270869031777973146549037945400892580065856002022904467088783950399576669819524453098660) (14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-681975037479461790907734150427088695317969318270869031777973146549037945400892580065856002022904467088783950399576669819524453098660 : Int) * (14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893 : Int) = (-1363950074958923581815468300854177390635938636541738063555946293098075890801785160131712004045808934177567900799153339639048906197320 : Int) * 1 * 14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogH0)) = N3.frac (-1363950074958923581815468300854177390635938636541738063555946293098075890801785160131712004045808934177567900799153339639048906197320) (14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1819320977801772454196656079393609457568795843654867001569673633476085055858295338614784212373102490662368257227567550838705254407457768252014561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1912354657112954732355331157158946287365059291817540579046533652188504488097046087504632833009240296832567397156465726433061394351338940150388151745965440041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48375143095 : Int) * (164235543568598570789466989978907767674746342033107766258224486301774167219178869230260649559160560386319062024355758535400390625 : Int) * (1912354657112954732355331157158946287365059291817540579046533652188504488097046087504632833009240296832567397156465726433061394351338940150388151745965440041 : Int) = (7944917921416062810552952759008594293072869713679401420297422245481192691602236027414151426572040776768573105754390194337261519603271484375 : Int) * 1051136484681 * 1819320977801772454196656079393609457568795843654867001569673633476085055858295338614784212373102490662368257227567550838705254407457768252014561 := rfl
  have hBridge32 : ((-q11EdgeS004G032082P05LogY) * q11EdgeS004G032082P05LogP6) = N3.frac (7944917921416062810552952759008594293072869713679401420297422245481192691602236027414151426572040776768573105754390194337261519603271484375) (1912354657112954732355331157158946287365059291817540579046533652188504488097046087504632833009240296832567397156465726433061394351338940150388151745965440041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1051136484681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-48375143095 : Int) * (-48375143095 : Int) * (1104887909427530147671761 : Int) = (2340154469461726179025 : Int) * 1051136484681 * 1051136484681 := rfl
  have hBridge37 : (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) = N3.frac (2340154469461726179025) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G032082P05LogY ^ 2) = (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogY) := pow_two q11EdgeS004G032082P05LogY
  have hBridge39 : (q11EdgeS004G032082P05LogY ^ 2) = N3.frac (2340154469461726179025) (1104887909427530147671761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1104887909427530147671761 - (2340154469461726179025 : Int) * 1) * (1104887909427530147671761 : Int) = (1102547754958068421492736 : Int) * 1 * 1104887909427530147671761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G032082P05LogY ^ 2)) = N3.frac (1102547754958068421492736) (1104887909427530147671761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1912354657112954732355331157158946287365059291817540579046533652188504488097046087504632833009240296832567397156465726433061394351338940150388151745965440041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1104887909427530147671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1908304286699943748448650051294345872899902310784093735815747587531686294636929336574123696044561015976470779807037597006720259221373349467881790417735254016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1102547754958068421492736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7944917921416062810552952759008594293072869713679401420297422245481192691602236027414151426572040776768573105754390194337261519603271484375 : Int) * 1104887909427530147671761 * (1908304286699943748448650051294345872899902310784093735815747587531686294636929336574123696044561015976470779807037597006720259221373349467881790417735254016 : Int) = (7944917921416062810552952759008594293072869713679401420297422245481192691602236027414151426572040776768573105754390194337261519603271484375 : Int) * 1912354657112954732355331157158946287365059291817540579046533652188504488097046087504632833009240296832567397156465726433061394351338940150388151745965440041 * (1102547754958068421492736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G032082P05LogY) * q11EdgeS004G032082P05LogP6) / ((1 : Rat) - (q11EdgeS004G032082P05LogY ^ 2))) = N3.frac (7944917921416062810552952759008594293072869713679401420297422245481192691602236027414151426572040776768573105754390194337261519603271484375) (1908304286699943748448650051294345872899902310784093735815747587531686294636929336574123696044561015976470779807037597006720259221373349467881790417735254016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1908304286699943748448650051294345872899902310784093735815747587531686294636929336574123696044561015976470779807037597006720259221373349467881790417735254016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (954152143349971874224325025647172936449951155392046867907873793765843147318464668287061848022280507988235389903518798503360129610686674733940895208867627008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7944917921416062810552952759008594293072869713679401420297422245481192691602236027414151426572040776768573105754390194337261519603271484375 : Int) * (954152143349971874224325025647172936449951155392046867907873793765843147318464668287061848022280507988235389903518798503360129610686674733940895208867627008 : Int) = (7944917921416062810552952759008594293072869713679401420297422245481192691602236027414151426572040776768573105754390194337261519603271484375 : Int) * 1 * 1908304286699943748448650051294345872899902310784093735815747587531686294636929336574123696044561015976470779807037597006720259221373349467881790417735254016 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G032082P05LogY) * q11EdgeS004G032082P05LogP6) / ((1 : Rat) - (q11EdgeS004G032082P05LogY ^ 2)))) = N3.frac (7944917921416062810552952759008594293072869713679401420297422245481192691602236027414151426572040776768573105754390194337261519603271484375) (954152143349971874224325025647172936449951155392046867907873793765843147318464668287061848022280507988235389903518798503360129610686674733940895208867627008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G032082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G032082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G032082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G032082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1002761341587 : Int) * 549755813888 - (501380670793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G032082P05LogUp - q11EdgeS004G032082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1002761341586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (501380670793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1002761341586 : Int) = (1 : Int) * 1099511627776 * (501380670793 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G032082P05LogUp - q11EdgeS004G032082P05LogDown) / q11EdgeS004G032082P05LogDown) = N3.frac (1) (1002761341586) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (954152143349971874224325025647172936449951155392046867907873793765843147318464668287061848022280507988235389903518798503360129610686674733940895208867627008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1363950074958923581815468300854177390635938636541738063555946293098075890801785160131712004045808934177567900799153339639048906197320 : Int) * 954152143349971874224325025647172936449951155392046867907873793765843147318464668287061848022280507988235389903518798503360129610686674733940895208867627008 - (7944917921416062810552952759008594293072869713679401420297422245481192691602236027414151426572040776768573105754390194337261519603271484375 : Int) * 14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893) * (73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616 : Int) = (-6767190418593827108904515998189765341341454659621591295671314090141029405995379433589446762586413581422489418659045804907289672454741894237731508492836300715 : Int) * 14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893 * 954152143349971874224325025647172936449951155392046867907873793765843147318464668287061848022280507988235389903518798503360129610686674733940895208867627008 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P05LogY) * q11EdgeS004G032082P05LogP6) / ((1 : Rat) - (q11EdgeS004G032082P05LogY ^ 2))))) = N3.frac (-6767190418593827108904515998189765341341454659621591295671314090141029405995379433589446762586413581422489418659045804907289672454741894237731508492836300715) (73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G032082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (35033090132688443334232820022026212743113631708711437620595112857804261371384515503932839535577582891032278548512910597209324827205121018654560533086208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6767190418593827108904515998189765341341454659621591295671314090141029405995379433589446762586413581422489418659045804907289672454741894237731508492836300715 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616) * (35033090132688443334232820022026212743113631708711437620595112857804261371384515503932839535577582891032278548512910597209324827205121018654560533086208000000000000000000000 : Int) = (21056239803553738381164899617123504142334763455739545336985337907198349526690190385701116936498556211043204686199357044660419603236987339536941659621643761175771862942486361 : Int) * 73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P05LogY) * q11EdgeS004G032082P05LogP6) / ((1 : Rat) - (q11EdgeS004G032082P05LogY ^ 2))))) + ((q11EdgeS004G032082P05LogK : Rat) * L2.lo)) = N3.frac (21056239803553738381164899617123504142334763455739545336985337907198349526690190385701116936498556211043204686199357044660419603236987339536941659621643761175771862942486361) (35033090132688443334232820022026212743113631708711437620595112857804261371384515503932839535577582891032278548512910597209324827205121018654560533086208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (954152143349971874224325025647172936449951155392046867907873793765843147318464668287061848022280507988235389903518798503360129610686674733940895208867627008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1363950074958923581815468300854177390635938636541738063555946293098075890801785160131712004045808934177567900799153339639048906197320 : Int) * 954152143349971874224325025647172936449951155392046867907873793765843147318464668287061848022280507988235389903518798503360129610686674733940895208867627008 + (7944917921416062810552952759008594293072869713679401420297422245481192691602236027414151426572040776768573105754390194337261519603271484375 : Int) * 14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893) * (73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616 : Int) = (-6767190418593825885387156100116092516186729772298070162449378183513210680192353629485772255842065359643169726564766182547031386278651966299457489589027706965 : Int) * 14808069100269594322844501800162885698062630732335664071826088664179012115839836267833535990722246545933769923311841200400937750060893 * 954152143349971874224325025647172936449951155392046867907873793765843147318464668287061848022280507988235389903518798503360129610686674733940895208867627008 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P05LogY) * q11EdgeS004G032082P05LogP6) / ((1 : Rat) - (q11EdgeS004G032082P05LogY ^ 2))))) = N3.frac (-6767190418593825885387156100116092516186729772298070162449378183513210680192353629485772255842065359643169726564766182547031386278651966299457489589027706965) (73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1002761341586 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6767190418593825885387156100116092516186729772298070162449378183513210680192353629485772255842065359643169726564766182547031386278651966299457489589027706965 : Int) * 1002761341586 + (1 : Int) * 73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616) * (73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616 : Int) = (-6767190418520558486664200007751517846320999917076887933201895833184069277016647177832130176725385986245445684963497634396821456846663910297129141814051969109 : Int) * 73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616 * 1002761341586 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P05LogY) * q11EdgeS004G032082P05LogP6) / ((1 : Rat) - (q11EdgeS004G032082P05LogY ^ 2))))) + ((q11EdgeS004G032082P05LogUp - q11EdgeS004G032082P05LogDown) / q11EdgeS004G032082P05LogDown)) = N3.frac (-6767190418520558486664200007751517846320999917076887933201895833184069277016647177832130176725385986245445684963497634396821456846663910297129141814051969109) (73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G032082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (35033090132688443334232820022026212743113631708711437620595112857804261371384515503932839535577582891032278548512910597209324827205121018654560533086208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6767190418520558486664200007751517846320999917076887933201895833184069277016647177832130176725385986245445684963497634396821456846663910297129141814051969109 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616) * (35033090132688443334232820022026212743113631708711437620595112857804261371384515503932839535577582891032278548512910597209324827205121018654560533086208000000000000000000000 : Int) = (21056239803588675582814463266051285881252938089490239458620805672969332143976700156035974165828881039493954796822365662836671177100326254134148298271969157503989106581041319 : Int) * 73469715037947834315273026974832316106646238965187608828906282119969922343521779458103762297715599115094125022570947484758729980022873954513448931082807279616 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P05LogY) * q11EdgeS004G032082P05LogP6) / ((1 : Rat) - (q11EdgeS004G032082P05LogY ^ 2))))) + ((q11EdgeS004G032082P05LogUp - q11EdgeS004G032082P05LogDown) / q11EdgeS004G032082P05LogDown)) + ((q11EdgeS004G032082P05LogK : Rat) * L2.hi)) = N3.frac (21056239803588675582814463266051285881252938089490239458620805672969332143976700156035974165828881039493954796822365662836671177100326254134148298271969157503989106581041319) (35033090132688443334232820022026212743113631708711437620595112857804261371384515503932839535577582891032278548512910597209324827205121018654560533086208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (35033090132688443334232820022026212743113631708711437620595112857804261371384515503932839535577582891032278548512910597209324827205121018654560533086208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (660848940631 : Int) * 35033090132688443334232820022026212743113631708711437620595112857804261371384515503932839535577582891032278548512910597209324827205121018654560533086208000000000000000000000 ≤ (21056239803553738381164899617123504142334763455739545336985337907198349526690190385701116936498556211043204686199357044660419603236987339536941659621643761175771862942486361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29676355560433348431394424967898505175062497719579699133221447754838060102368236612690277227677382775743038426994830101008674668548409028457282334250664677113151851788763136 rfl
  have hInt115 : (21056239803553738381164899617123504142334763455739545336985337907198349526690190385701116936498556211043204686199357044660419603236987339536941659621643761175771862942486361 : Int) * 1099511627776 < ((660848940631 : Int)+1) * 35033090132688443334232820022026212743113631708711437620595112857804261371384515503932839535577582891032278548512910597209324827205121018654560533086208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5356734572255094902838395054127707568051133989131738487373665102966201269016278891242562307900200115289240121518080496200650158656711990197278198835543322886848148211236863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P05LogY) * q11EdgeS004G032082P05LogP6) / ((1 : Rat) - (q11EdgeS004G032082P05LogY ^ 2))))) + ((q11EdgeS004G032082P05LogK : Rat) * L2.lo))) = N3.frac (660848940631) 1099511627776 := root129_rdn_cert (660848940631 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35033090132688443334232820022026212743113631708711437620595112857804261371384515503932839535577582891032278548512910597209324827205121018654560533086208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((660848940633 : Int)-1) * 35033090132688443334232820022026212743113631708711437620595112857804261371384515503932839535577582891032278548512910597209324827205121018654560533086208000000000000000000000 < (21056239803588675582814463266051285881252938089490239458620805672969332143976700156035974165828881039493954796822365662836671177100326254134148298271969157503989106581041319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33057124883394985049865101772642333257807187860155963950657328056724992477590509922304220220812010264027035127928747948361016800483006654855433990074931790292694714804076543 rfl
  have hInt119 : (21056239803588675582814463266051285881252938089490239458620805672969332143976700156035974165828881039493954796822365662836671177100326254134148298271969157503989106581041319 : Int) * 1099511627776 ≤ (660848940633 : Int) * 35033090132688443334232820022026212743113631708711437620595112857804261371384515503932839535577582891032278548512910597209324827205121018654560533086208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1975965249293458284367718249383879485306443848555473669937784801079268893794005581628619314765572627005243420584162648848308026722114363799126543011276209707305285195923456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P05LogY) * q11EdgeS004G032082P05LogP6) / ((1 : Rat) - (q11EdgeS004G032082P05LogY ^ 2))))) + ((q11EdgeS004G032082P05LogUp - q11EdgeS004G032082P05LogDown) / q11EdgeS004G032082P05LogDown)) + ((q11EdgeS004G032082P05LogK : Rat) * L2.hi))) = N3.frac (660848940633) 1099511627776 := root129_rup_cert (660848940633 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G032082P05LogPositive.lo = N3.frac (660848940631) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G032082P05LogPositive.hi = N3.frac (660848940633) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (660848940631 : Int) * 1099511627776 = (660848940631 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P05LogY) * q11EdgeS004G032082P05LogP6) / ((1 : Rat) - (q11EdgeS004G032082P05LogY ^ 2))))) + ((q11EdgeS004G032082P05LogK : Rat) * L2.lo))) = q11EdgeS004G032082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (660848940633 : Int) * 1099511627776 = (660848940633 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G032082P05LogY * q11EdgeS004G032082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P05LogY) * q11EdgeS004G032082P05LogP6) / ((1 : Rat) - (q11EdgeS004G032082P05LogY ^ 2))))) + ((q11EdgeS004G032082P05LogUp - q11EdgeS004G032082P05LogDown) / q11EdgeS004G032082P05LogDown)) + ((q11EdgeS004G032082P05LogK : Rat) * L2.hi))) = q11EdgeS004G032082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G032082P05LogValue : QI := ⟨((660848940631 : Rat) / 1099511627776), ((660848940633 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082P05LogValue_exact : logI q11EdgeS004G032082P05LogArgument = q11EdgeS004G032082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082P05LogArgument q11EdgeS004G032082P05LogK q11EdgeS004G032082P05LogPositive q11EdgeS004G032082P05LogValue q11EdgeS004G032082P05LogK_exact q11EdgeS004G032082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P05LogArgument = N3.frac (74591293863391456860639879624547959184409) (40894074956999397100985452991698506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40894074956999397100985452991698506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40894074956999397100985452991698506249999 rfl
  have hInt7 : (0 : Int) * 40894074956999397100985452991698506250000 < (74591293863391456860639879624547959184409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74591293863391456860639879624547959184408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P05LogPositive.lo = N3.frac (660848940631) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G032082P05LogPositive.hi = N3.frac (660848940633) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G032082P05LogValue.lo = N3.frac (660848940631) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G032082P05LogValue.hi = N3.frac (660848940633) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (660848940631 : Int) * 1099511627776 = (660848940631 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G032082P05LogPositive.lo = q11EdgeS004G032082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (660848940633 : Int) * 1099511627776 = (660848940633 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G032082P05LogPositive.hi = q11EdgeS004G032082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082P05AtanMagnitude : Rat := ((192149899655433262597 : Rat) / 194086861806250000000)
def q11EdgeS004G032082P05AtanReduced : Rat := ((192149899655433262597 : Rat) / 194086861806250000000)
def q11EdgeS004G032082P05AtanRatio : Rat := ((186339013202983050388 : Rat) / 1352797146191299787791)
def q11EdgeS004G032082P05AtanDown : Rat := ((151450579491 : Rat) / 1099511627776)
def q11EdgeS004G032082P05AtanUp : Rat := ((37862644873 : Rat) / 274877906944)
def q11EdgeS004G032082P05AtanIndex : Nat := 3
theorem q11EdgeS004G032082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082P05AtanArgument = q11EdgeS004G032082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082P05AtanArgument = N3.frac (192149899655433262597) (194086861806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (194086861806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194086861806249999999 rfl
  have hInt5 : (0 : Int) * 194086861806250000000 ≤ (192149899655433262597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192149899655433262597 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P05AtanMagnitude = N3.frac (192149899655433262597) (194086861806250000000) := rfl
  have hInt8 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (192149899655433262597 : Int) * 194086861806250000000 = (192149899655433262597 : Int) * 194086861806250000000 := rfl
  have hBridge11 : q11EdgeS004G032082P05AtanArgument = q11EdgeS004G032082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082P05AtanMagnitude = q11EdgeS004G032082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G032082P05AtanMagnitude = N3.frac (192149899655433262597) (194086861806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (194086861806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194086861806249999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (192149899655433262597 : Int) * 1 ≤ (1 : Int) * 194086861806250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1936962150816737403 rfl
  have hBridge6 : q11EdgeS004G032082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P05AtanReduced = N3.frac (192149899655433262597) (194086861806250000000) := rfl
  have hInt8 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (192149899655433262597 : Int) * 194086861806250000000 = (192149899655433262597 : Int) * 194086861806250000000 := rfl
  have hBridge11 : q11EdgeS004G032082P05AtanMagnitude = q11EdgeS004G032082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P05AtanIndex_exact : atIdx q11EdgeS004G032082P05AtanReduced = q11EdgeS004G032082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G032082P05AtanReduced = N3.frac (192149899655433262597) (194086861806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (194086861806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194086861806249999999 rfl
  have hInt12 : (1 : Int) * 194086861806250000000 ≤ (192149899655433262597 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1343112335437216100776 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (194086861806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194086861806249999999 rfl
  have hInt24 : (3 : Int) * 194086861806250000000 ≤ (192149899655433262597 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954938611824716100776 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (194086861806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194086861806249999999 rfl
  have hInt36 : (5 : Int) * 194086861806250000000 ≤ (192149899655433262597 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566764888212216100776 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G032082P05AtanIndex]
theorem q11EdgeS004G032082P05AtanRatio_exact : (q11EdgeS004G032082P05AtanReduced - (q11EdgeS004G032082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082P05AtanReduced * ((q11EdgeS004G032082P05AtanIndex : Rat) / 4)) = q11EdgeS004G032082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G032082P05AtanReduced = N3.frac (192149899655433262597) (194086861806250000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G032082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G032082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G032082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192149899655433262597 : Int) * 4 - (3 : Int) * 194086861806250000000) * (194086861806250000000 : Int) = (46584753300745762597 : Int) * 194086861806250000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G032082P05AtanReduced - ((q11EdgeS004G032082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (46584753300745762597) (194086861806250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (776347447225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192149899655433262597 : Int) * (3 : Int) * (776347447225000000000 : Int) = (576449698966299787791 : Int) * 194086861806250000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G032082P05AtanReduced * ((q11EdgeS004G032082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (576449698966299787791) (776347447225000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (776347447225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (776347447225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 776347447225000000000 + (576449698966299787791 : Int) * 1) * (776347447225000000000 : Int) = (1352797146191299787791 : Int) * 1 * 776347447225000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082P05AtanReduced * ((q11EdgeS004G032082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1352797146191299787791) (776347447225000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (194086861806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (776347447225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1352797146191299787791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1352797146191299787791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (46584753300745762597 : Int) * 776347447225000000000 * (1352797146191299787791 : Int) = (186339013202983050388 : Int) * 194086861806250000000 * (1352797146191299787791 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P05AtanReduced - ((q11EdgeS004G032082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P05AtanReduced * ((q11EdgeS004G032082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (186339013202983050388) (1352797146191299787791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082P05AtanRatio = N3.frac (186339013202983050388) (1352797146191299787791) := rfl
  have hInt35 : (1352797146191299787791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1352797146191299787791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (186339013202983050388 : Int) * 1352797146191299787791 = (186339013202983050388 : Int) * 1352797146191299787791 := rfl
  have hBridge38 : ((q11EdgeS004G032082P05AtanReduced - ((q11EdgeS004G032082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P05AtanReduced * ((q11EdgeS004G032082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082P05AtanDown_exact : rdn q11EdgeS004G032082P05AtanRatio = q11EdgeS004G032082P05AtanDown := by
  have hBridge1 : q11EdgeS004G032082P05AtanRatio = N3.frac (186339013202983050388) (1352797146191299787791) := rfl
  have hInt2 : 0 < (1352797146191299787791 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (151450579491 : Int) * 1352797146191299787791 ≤ (186339013202983050388 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542052827595431582707 rfl
  have hInt4 : (186339013202983050388 : Int) * 1099511627776 < ((151450579491 : Int)+1) * 1352797146191299787791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810744318595868205083 rfl
  have hBridge5 : (rdn q11EdgeS004G032082P05AtanRatio) = N3.frac (151450579491) 1099511627776 := root129_rdn_cert (151450579491 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (151450579491 : Int) * 1099511627776 = (151450579491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082P05AtanRatio) = q11EdgeS004G032082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082P05AtanUp_exact : rup q11EdgeS004G032082P05AtanRatio = q11EdgeS004G032082P05AtanUp := by
  have hBridge1 : q11EdgeS004G032082P05AtanRatio = N3.frac (186339013202983050388) (1352797146191299787791) := rfl
  have hInt2 : 0 < (1352797146191299787791 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((151450579492 : Int)-1) * 1352797146191299787791 < (186339013202983050388 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542052827595431582706 rfl
  have hInt4 : (186339013202983050388 : Int) * 1099511627776 ≤ (151450579492 : Int) * 1352797146191299787791 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810744318595868205084 rfl
  have hBridge5 : (rup q11EdgeS004G032082P05AtanRatio) = N3.frac (151450579492) 1099511627776 := root129_rup_cert (151450579492 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P05AtanUp = N3.frac (37862644873) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (151450579492 : Int) * 274877906944 = (37862644873 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082P05AtanRatio) = q11EdgeS004G032082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082P05AtanH0 : Rat := ((987949295620545077271344489381086143671588881642560702888085290996998546157034896847723759722422718563795113315840262601637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G032082P05AtanH1 : Rat := ((813118378991919252039374552124869700168386843522654486661701287403636807766909352443901867281917449 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G032082P05AtanH2 : Rat := ((134230252114650436976245750513292808123826237946838062386935120431403856277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G032082P05AtanH3 : Rat := ((15842959840783990521534443384608392478894121152695 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G032082P05AtanH4 : Rat := ((13091748513507483533396207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G032082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P05AtanP1 : Rat := ((22937278028159709819081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G032082P05AtanP2 : Rat := ((526118723341098185832150460130846885751684561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G032082P05AtanP3 : Rat := ((12067731433095208493398379128260474345005009004722839525928290908441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G032082P05AtanP4 : Rat := ((276800911050067013011603357233791401767974211445855327252027983933010512183914649245762721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G032082P05AtanP5 : Rat := ((6349059455203292328903901971310687624045416271663700054294582288050500483213422062896724187324180525276764279401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G032082P05AtanP6 : Rat := ((145630141941314134545953450251935318931461440295023465438628272437685149302317621178336984450263211698281325550028345871744217045050481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G032082P05AtanH6_exact : hsum (-q11EdgeS004G032082P05AtanDown ^ 2) 6 0 = q11EdgeS004G032082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge8 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (-22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082P05AtanH5_exact : hsum (-q11EdgeS004G032082P05AtanDown ^ 2) 5 1 = q11EdgeS004G032082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge8 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (-22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-22937278028159709819081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH6)) = q11EdgeS004G032082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P05AtanDown ^ 2) 5 0 q11EdgeS004G032082P05AtanH6 q11EdgeS004G032082P05AtanH5 q11EdgeS004G032082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_55d0db0688ee9914 : q11EdgeS004G032082P05AtanH4 = N3.frac (13091748513507483533396207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanH4_exact : hsum (-q11EdgeS004G032082P05AtanDown ^ 2) 4 2 = q11EdgeS004G032082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge8 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (-22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P05AtanH4 = N3.frac (13091748513507483533396207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_55d0db0688ee9914
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22937278028159709819081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-22937278028159709819081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH5) = N3.frac (-22937278028159709819081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-22937278028159709819081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13091748513507483533396207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH5)) = N3.frac (13091748513507483533396207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13091748513507483533396207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13091748513507483533396207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH5)) = q11EdgeS004G032082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P05AtanDown ^ 2) 4 1 q11EdgeS004G032082P05AtanH5 q11EdgeS004G032082P05AtanH4 q11EdgeS004G032082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ea7872658031807f : q11EdgeS004G032082P05AtanH3 = N3.frac (15842959840783990521534443384608392478894121152695) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanH3_exact : hsum (-q11EdgeS004G032082P05AtanDown ^ 2) 3 3 = q11EdgeS004G032082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge8 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (-22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P05AtanH3 = N3.frac (15842959840783990521534443384608392478894121152695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea7872658031807f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P05AtanH4 = N3.frac (13091748513507483533396207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_55d0db0688ee9914
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22937278028159709819081 : Int) * (13091748513507483533396207 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-33365452836563082672298539324388676760162402863 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH4) = N3.frac (-33365452836563082672298539324388676760162402863) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-33365452836563082672298539324388676760162402863 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15842959840783990521534443384608392478894121152695 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH4)) = N3.frac (15842959840783990521534443384608392478894121152695) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15842959840783990521534443384608392478894121152695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15842959840783990521534443384608392478894121152695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH4)) = q11EdgeS004G032082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P05AtanDown ^ 2) 3 2 q11EdgeS004G032082P05AtanH4 q11EdgeS004G032082P05AtanH3 q11EdgeS004G032082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5b9da921614737f0 : q11EdgeS004G032082P05AtanH2 = N3.frac (134230252114650436976245750513292808123826237946838062386935120431403856277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanH2_exact : hsum (-q11EdgeS004G032082P05AtanDown ^ 2) 2 4 = q11EdgeS004G032082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge8 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (-22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P05AtanH2 = N3.frac (134230252114650436976245750513292808123826237946838062386935120431403856277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b9da921614737f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P05AtanH3 = N3.frac (15842959840783990521534443384608392478894121152695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea7872658031807f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-22937278028159709819081 : Int) * (15842959840783990521534443384608392478894121152695 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-363394374657031280333631408782383518978004422516919477685711413625573295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH3) = N3.frac (-363394374657031280333631408782383518978004422516919477685711413625573295) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-363394374657031280333631408782383518978004422516919477685711413625573295 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134230252114650436976245750513292808123826237946838062386935120431403856277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH3)) = N3.frac (134230252114650436976245750513292808123826237946838062386935120431403856277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134230252114650436976245750513292808123826237946838062386935120431403856277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134230252114650436976245750513292808123826237946838062386935120431403856277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH3)) = q11EdgeS004G032082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P05AtanDown ^ 2) 2 3 q11EdgeS004G032082P05AtanH3 q11EdgeS004G032082P05AtanH2 q11EdgeS004G032082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a921b02eaab38645 : q11EdgeS004G032082P05AtanH1 = N3.frac (813118378991919252039374552124869700168386843522654486661701287403636807766909352443901867281917449) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanH1_exact : hsum (-q11EdgeS004G032082P05AtanDown ^ 2) 1 5 = q11EdgeS004G032082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge8 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (-22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P05AtanH1 = N3.frac (813118378991919252039374552124869700168386843522654486661701287403636807766909352443901867281917449) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a921b02eaab38645
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P05AtanH2 = N3.frac (134230252114650436976245750513292808123826237946838062386935120431403856277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b9da921614737f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-22937278028159709819081 : Int) * (134230252114650436976245750513292808123826237946838062386935120431403856277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-3078876612543709894236268250135954651218132528218943255969910535972595552879086438312845396221437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH2) = N3.frac (-3078876612543709894236268250135954651218132528218943255969910535972595552879086438312845396221437) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-3078876612543709894236268250135954651218132528218943255969910535972595552879086438312845396221437 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (813118378991919252039374552124869700168386843522654486661701287403636807766909352443901867281917449 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH2)) = N3.frac (813118378991919252039374552124869700168386843522654486661701287403636807766909352443901867281917449) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (813118378991919252039374552124869700168386843522654486661701287403636807766909352443901867281917449 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (813118378991919252039374552124869700168386843522654486661701287403636807766909352443901867281917449 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH2)) = q11EdgeS004G032082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P05AtanDown ^ 2) 1 4 q11EdgeS004G032082P05AtanH2 q11EdgeS004G032082P05AtanH1 q11EdgeS004G032082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e0d3a4bad0c3d97a : q11EdgeS004G032082P05AtanH0 = N3.frac (987949295620545077271344489381086143671588881642560702888085290996998546157034896847723759722422718563795113315840262601637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanH0_exact : hsum (-q11EdgeS004G032082P05AtanDown ^ 2) 0 6 = q11EdgeS004G032082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge8 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (-22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P05AtanH0 = N3.frac (987949295620545077271344489381086143671588881642560702888085290996998546157034896847723759722422718563795113315840262601637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e0d3a4bad0c3d97a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P05AtanH1 = N3.frac (813118378991919252039374552124869700168386843522654486661701287403636807766909352443901867281917449) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a921b02eaab38645
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-22937278028159709819081 : Int) * (813118378991919252039374552124869700168386843522654486661701287403636807766909352443901867281917449 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-6216907442914729746184391840073427945347848596690349551718561271150788319448963084689701290430346539027607893667522348123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH1) = N3.frac (-6216907442914729746184391840073427945347848596690349551718561271150788319448963084689701290430346539027607893667522348123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-6216907442914729746184391840073427945347848596690349551718561271150788319448963084689701290430346539027607893667522348123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (987949295620545077271344489381086143671588881642560702888085290996998546157034896847723759722422718563795113315840262601637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH1)) = N3.frac (987949295620545077271344489381086143671588881642560702888085290996998546157034896847723759722422718563795113315840262601637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (987949295620545077271344489381086143671588881642560702888085290996998546157034896847723759722422718563795113315840262601637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (987949295620545077271344489381086143671588881642560702888085290996998546157034896847723759722422718563795113315840262601637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P05AtanDown ^ 2)) * q11EdgeS004G032082P05AtanH1)) = q11EdgeS004G032082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P05AtanDown ^ 2) 0 5 q11EdgeS004G032082P05AtanH1 q11EdgeS004G032082P05AtanH0 q11EdgeS004G032082P05AtanH1_exact hBridge33
theorem q11EdgeS004G032082P05AtanP0_exact : (q11EdgeS004G032082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G032082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3c93c8abb8c5033d : q11EdgeS004G032082P05AtanP1 = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanP1_exact : (q11EdgeS004G032082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G032082P05AtanP1 = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c93c8abb8c5033d
  have hBridge2 : q11EdgeS004G032082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge10 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22937278028159709819081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P05AtanP0 * (q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22937278028159709819081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (22937278028159709819081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P05AtanP0 * (q11EdgeS004G032082P05AtanDown ^ 2)) = q11EdgeS004G032082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P05AtanDown ^ 2) 0 q11EdgeS004G032082P05AtanP0 q11EdgeS004G032082P05AtanP1 q11EdgeS004G032082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94ee154cc332e0df : q11EdgeS004G032082P05AtanP2 = N3.frac (526118723341098185832150460130846885751684561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanP2_exact : (q11EdgeS004G032082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G032082P05AtanP2 = N3.frac (526118723341098185832150460130846885751684561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_94ee154cc332e0df
  have hBridge2 : q11EdgeS004G032082P05AtanP1 = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c93c8abb8c5033d
  have hBridge3 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge10 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22937278028159709819081 : Int) * (22937278028159709819081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (526118723341098185832150460130846885751684561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P05AtanP1 * (q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (526118723341098185832150460130846885751684561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (526118723341098185832150460130846885751684561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (526118723341098185832150460130846885751684561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P05AtanP1 * (q11EdgeS004G032082P05AtanDown ^ 2)) = q11EdgeS004G032082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P05AtanDown ^ 2) 1 q11EdgeS004G032082P05AtanP1 q11EdgeS004G032082P05AtanP2 q11EdgeS004G032082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a5952b0aa63543c : q11EdgeS004G032082P05AtanP3 = N3.frac (12067731433095208493398379128260474345005009004722839525928290908441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanP3_exact : (q11EdgeS004G032082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G032082P05AtanP3 = N3.frac (12067731433095208493398379128260474345005009004722839525928290908441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a5952b0aa63543c
  have hBridge2 : q11EdgeS004G032082P05AtanP2 = N3.frac (526118723341098185832150460130846885751684561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_94ee154cc332e0df
  have hBridge3 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge10 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (526118723341098185832150460130846885751684561 : Int) * (22937278028159709819081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (12067731433095208493398379128260474345005009004722839525928290908441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P05AtanP2 * (q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (12067731433095208493398379128260474345005009004722839525928290908441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12067731433095208493398379128260474345005009004722839525928290908441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (12067731433095208493398379128260474345005009004722839525928290908441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P05AtanP2 * (q11EdgeS004G032082P05AtanDown ^ 2)) = q11EdgeS004G032082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P05AtanDown ^ 2) 2 q11EdgeS004G032082P05AtanP2 q11EdgeS004G032082P05AtanP3 q11EdgeS004G032082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c04c1134a73a2339 : q11EdgeS004G032082P05AtanP4 = N3.frac (276800911050067013011603357233791401767974211445855327252027983933010512183914649245762721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanP4_exact : (q11EdgeS004G032082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G032082P05AtanP4 = N3.frac (276800911050067013011603357233791401767974211445855327252027983933010512183914649245762721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c04c1134a73a2339
  have hBridge2 : q11EdgeS004G032082P05AtanP3 = N3.frac (12067731433095208493398379128260474345005009004722839525928290908441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a5952b0aa63543c
  have hBridge3 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge10 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12067731433095208493398379128260474345005009004722839525928290908441 : Int) * (22937278028159709819081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (276800911050067013011603357233791401767974211445855327252027983933010512183914649245762721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P05AtanP3 * (q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (276800911050067013011603357233791401767974211445855327252027983933010512183914649245762721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276800911050067013011603357233791401767974211445855327252027983933010512183914649245762721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (276800911050067013011603357233791401767974211445855327252027983933010512183914649245762721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P05AtanP3 * (q11EdgeS004G032082P05AtanDown ^ 2)) = q11EdgeS004G032082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P05AtanDown ^ 2) 3 q11EdgeS004G032082P05AtanP3 q11EdgeS004G032082P05AtanP4 q11EdgeS004G032082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_40983eb09da1713f : q11EdgeS004G032082P05AtanP5 = N3.frac (6349059455203292328903901971310687624045416271663700054294582288050500483213422062896724187324180525276764279401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanP5_exact : (q11EdgeS004G032082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G032082P05AtanP5 = N3.frac (6349059455203292328903901971310687624045416271663700054294582288050500483213422062896724187324180525276764279401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40983eb09da1713f
  have hBridge2 : q11EdgeS004G032082P05AtanP4 = N3.frac (276800911050067013011603357233791401767974211445855327252027983933010512183914649245762721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c04c1134a73a2339
  have hBridge3 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge10 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (276800911050067013011603357233791401767974211445855327252027983933010512183914649245762721 : Int) * (22937278028159709819081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6349059455203292328903901971310687624045416271663700054294582288050500483213422062896724187324180525276764279401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P05AtanP4 * (q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (6349059455203292328903901971310687624045416271663700054294582288050500483213422062896724187324180525276764279401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6349059455203292328903901971310687624045416271663700054294582288050500483213422062896724187324180525276764279401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6349059455203292328903901971310687624045416271663700054294582288050500483213422062896724187324180525276764279401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P05AtanP4 * (q11EdgeS004G032082P05AtanDown ^ 2)) = q11EdgeS004G032082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P05AtanDown ^ 2) 4 q11EdgeS004G032082P05AtanP4 q11EdgeS004G032082P05AtanP5 q11EdgeS004G032082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b4f917c1b6766d60 : q11EdgeS004G032082P05AtanP6 = N3.frac (145630141941314134545953450251935318931461440295023465438628272437685149302317621178336984450263211698281325550028345871744217045050481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanP6_exact : (q11EdgeS004G032082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G032082P05AtanP6 = N3.frac (145630141941314134545953450251935318931461440295023465438628272437685149302317621178336984450263211698281325550028345871744217045050481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b4f917c1b6766d60
  have hBridge2 : q11EdgeS004G032082P05AtanP5 = N3.frac (6349059455203292328903901971310687624045416271663700054294582288050500483213422062896724187324180525276764279401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40983eb09da1713f
  have hBridge3 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151450579491 : Int) * (151450579491 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (22937278028159709819081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P05AtanDown ^ 2) = (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanDown) := pow_two q11EdgeS004G032082P05AtanDown
  have hBridge10 : (q11EdgeS004G032082P05AtanDown ^ 2) = N3.frac (22937278028159709819081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6349059455203292328903901971310687624045416271663700054294582288050500483213422062896724187324180525276764279401 : Int) * (22937278028159709819081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (145630141941314134545953450251935318931461440295023465438628272437685149302317621178336984450263211698281325550028345871744217045050481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P05AtanP5 * (q11EdgeS004G032082P05AtanDown ^ 2)) = N3.frac (145630141941314134545953450251935318931461440295023465438628272437685149302317621178336984450263211698281325550028345871744217045050481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145630141941314134545953450251935318931461440295023465438628272437685149302317621178336984450263211698281325550028345871744217045050481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (145630141941314134545953450251935318931461440295023465438628272437685149302317621178336984450263211698281325550028345871744217045050481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P05AtanP5 * (q11EdgeS004G032082P05AtanDown ^ 2)) = q11EdgeS004G032082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P05AtanDown ^ 2) 5 q11EdgeS004G032082P05AtanP5 q11EdgeS004G032082P05AtanP6 q11EdgeS004G032082P05AtanP5_exact hBridge19
def q11EdgeS004G032082P05AtanSeries : QI := ⟨((2351519588052747148549383861617228960721774837418803551113313588905659041082749415401905853123705597778606824603434002570958379580108495141667370971993680578061 : Rat) / (5005 * 2 ^ 520)), ((2351519588085354442472759231966405274858409796656318483111387926935684033680428603021998240771543537748455362918060244453758491043889128470430959590566342490611 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G032082P05AtanShifted : QI := ⟨((1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G032082P05AtanPositive : QI := ⟨((1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G032082P05AtanValue : QI := ⟨((53627528237 : Rat) / 68719476736), ((858040451795 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7b3723f470b18a0b : q11EdgeS004G032082P05AtanSeries.lo = N3.frac (2351519588052747148549383861617228960721774837418803551113313588905659041082749415401905853123705597778606824603434002570958379580108495141667370971993680578061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9c7cbd96b3a916f : q11EdgeS004G032082P05AtanSeries.hi = N3.frac (2351519588085354442472759231966405274858409796656318483111387926935684033680428603021998240771543537748455362918060244453758491043889128470430959590566342490611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanSeries_exact : atser q11EdgeS004G032082P05AtanRatio = q11EdgeS004G032082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082P05AtanRatio q11EdgeS004G032082P05AtanDown q11EdgeS004G032082P05AtanUp q11EdgeS004G032082P05AtanH0 q11EdgeS004G032082P05AtanP6 q11EdgeS004G032082P05AtanSeries
    q11EdgeS004G032082P05AtanDown_exact q11EdgeS004G032082P05AtanUp_exact q11EdgeS004G032082P05AtanH0_exact q11EdgeS004G032082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P05AtanDown = N3.frac (151450579491) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082P05AtanUp = N3.frac (37862644873) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G032082P05AtanH0 = N3.frac (987949295620545077271344489381086143671588881642560702888085290996998546157034896847723759722422718563795113315840262601637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e0d3a4bad0c3d97a
  have hBridge7 : q11EdgeS004G032082P05AtanP6 = N3.frac (145630141941314134545953450251935318931461440295023465438628272437685149302317621178336984450263211698281325550028345871744217045050481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b4f917c1b6766d60
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (151450579491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151450579491 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G032082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (151450579491 : Int) * (987949295620545077271344489381086143671588881642560702888085290996998546157034896847723759722422718563795113315840262601637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (149625493329456820398032495965454992394052618517478430381544794640928794957167446213897172594250166032950373163878018280607538935226767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanH0) = N3.frac (149625493329456820398032495965454992394052618517478430381544794640928794957167446213897172594250166032950373163878018280607538935226767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (151450579491 : Int) * (145630141941314134545953450251935318931461440295023465438628272437685149302317621178336984450263211698281325550028345871744217045050481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22055769388368609391053792209766443996419738044202801844123262356823639048440858076799750550669819479183517003295417293751839234400975000798285171 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanP6) = N3.frac (22055769388368609391053792209766443996419738044202801844123262356823639048440858076799750550669819479183517003295417293751839234400975000798285171) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22055769388368609391053792209766443996419738044202801844123262356823639048440858076799750550669819479183517003295417293751839234400975000798285171 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22055769388368609391053792209766443996419738044202801844123262356823639048440858076799750550669819479183517003295417293751839234400975000798285171 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanP6) / (13 : Rat)) = N3.frac (22055769388368609391053792209766443996419738044202801844123262356823639048440858076799750550669819479183517003295417293751839234400975000798285171) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((149625493329456820398032495965454992394052618517478430381544794640928794957167446213897172594250166032950373163878018280607538935226767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22055769388368609391053792209766443996419738044202801844123262356823639048440858076799750550669819479183517003295417293751839234400975000798285171 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2351519588052747148549383861617228960721774837418803551113313588905659041082749415401905853123705597778606824603434002570958379580108495141667370971993680578061 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanH0) - ((q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanP6) / (13 : Rat))) = N3.frac (2351519588052747148549383861617228960721774837418803551113313588905659041082749415401905853123705597778606824603434002570958379580108495141667370971993680578061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((149625493329456820398032495965454992394052618517478430381544794640928794957167446213897172594250166032950373163878018280607538935226767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22055769388368609391053792209766443996419738044202801844123262356823639048440858076799750550669819479183517003295417293751839234400975000798285171 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2351519588069730090978427690848340380723294999296046749407349746325633953097503617469205313842841405702622585602405310663495850896297411352156121722608360159731 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanH0) + ((q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanP6) / (13 : Rat))) = N3.frac (2351519588069730090978427690848340380723294999296046749407349746325633953097503617469205313842841405702622585602405310663495850896297411352156121722608360159731) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37862644873 : Int) * 1099511627776 - (151450579491 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G032082P05AtanUp - q11EdgeS004G032082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2351519588069730090978427690848340380723294999296046749407349746325633953097503617469205313842841405702622585602405310663495850896297411352156121722608360159731 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2351519588085354442472759231966405274858409796656318483111387926935684033680428603021998240771543537748455362918060244453758491043889128470430959590566342490611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanH0) + ((q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P05AtanUp - q11EdgeS004G032082P05AtanDown)) = N3.frac (2351519588085354442472759231966405274858409796656318483111387926935684033680428603021998240771543537748455362918060244453758491043889128470430959590566342490611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G032082P05AtanSeries.lo = N3.frac (2351519588052747148549383861617228960721774837418803551113313588905659041082749415401905853123705597778606824603434002570958379580108495141667370971993680578061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b3723f470b18a0b
  have hBridge52 : q11EdgeS004G032082P05AtanSeries.hi = N3.frac (2351519588085354442472759231966405274858409796656318483111387926935684033680428603021998240771543537748455362918060244453758491043889128470430959590566342490611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9c7cbd96b3a916f
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2351519588052747148549383861617228960721774837418803551113313588905659041082749415401905853123705597778606824603434002570958379580108495141667370971993680578061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2351519588052747148549383861617228960721774837418803551113313588905659041082749415401905853123705597778606824603434002570958379580108495141667370971993680578061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanH0) - ((q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanP6) / (13 : Rat))) = q11EdgeS004G032082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2351519588085354442472759231966405274858409796656318483111387926935684033680428603021998240771543537748455362918060244453758491043889128470430959590566342490611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2351519588085354442472759231966405274858409796656318483111387926935684033680428603021998240771543537748455362918060244453758491043889128470430959590566342490611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanH0) + ((q11EdgeS004G032082P05AtanDown * q11EdgeS004G032082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P05AtanUp - q11EdgeS004G032082P05AtanDown)) = q11EdgeS004G032082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_31dd31700a9b4fef : q11EdgeS004G032082P05AtanShifted.lo = N3.frac (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a80a1bb3efaa9afc : q11EdgeS004G032082P05AtanShifted.hi = N3.frac (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanShifted_exact : atanS q11EdgeS004G032082P05AtanReduced = q11EdgeS004G032082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082P05AtanReduced q11EdgeS004G032082P05AtanRatio q11EdgeS004G032082P05AtanIndex q11EdgeS004G032082P05AtanSeries q11EdgeS004G032082P05AtanShifted
    q11EdgeS004G032082P05AtanIndex_exact q11EdgeS004G032082P05AtanRatio_exact q11EdgeS004G032082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082P05AtanSeries.lo = N3.frac (2351519588052747148549383861617228960721774837418803551113313588905659041082749415401905853123705597778606824603434002570958379580108495141667370971993680578061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b3723f470b18a0b
  have hBridge9 : q11EdgeS004G032082P05AtanSeries.hi = N3.frac (2351519588085354442472759231966405274858409796656318483111387926935684033680428603021998240771543537748455362918060244453758491043889128470430959590566342490611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9c7cbd96b3a916f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2351519588052747148549383861617228960721774837418803551113313588905659041082749415401905853123705597778606824603434002570958379580108495141667370971993680578061 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G032082P05AtanSeries.lo) = N3.frac (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2351519588085354442472759231966405274858409796656318483111387926935684033680428603021998240771543537748455362918060244453758491043889128470430959590566342490611 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G032082P05AtanSeries.hi) = N3.frac (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082P05AtanShifted.lo = N3.frac (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31dd31700a9b4fef
  have hBridge21 : q11EdgeS004G032082P05AtanShifted.hi = N3.frac (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a80a1bb3efaa9afc
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G032082P05AtanSeries.lo) = q11EdgeS004G032082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G032082P05AtanSeries.hi) = q11EdgeS004G032082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2691e253f814f8ea : q11EdgeS004G032082P05AtanPositive.lo = N3.frac (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d24fd33202aadcb : q11EdgeS004G032082P05AtanPositive.hi = N3.frac (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P05AtanPositive_exact : atanP q11EdgeS004G032082P05AtanMagnitude = q11EdgeS004G032082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082P05AtanMagnitude q11EdgeS004G032082P05AtanReduced q11EdgeS004G032082P05AtanShifted q11EdgeS004G032082P05AtanPositive
    q11EdgeS004G032082P05AtanReduced_exact q11EdgeS004G032082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P05AtanMagnitude = N3.frac (192149899655433262597) (194086861806250000000) := rfl
  have hInt5 : 0 < (194086861806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194086861806249999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (192149899655433262597 : Int) * 1 ≤ (1 : Int) * 194086861806250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1936962150816737403 rfl
  have hBridge8 : q11EdgeS004G032082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P05AtanShifted.lo = N3.frac (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31dd31700a9b4fef
  have hBridge10 : q11EdgeS004G032082P05AtanShifted.hi = N3.frac (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a80a1bb3efaa9afc
  have hBridge11 : q11EdgeS004G032082P05AtanPositive.lo = N3.frac (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2691e253f814f8ea
  have hBridge12 : q11EdgeS004G032082P05AtanPositive.hi = N3.frac (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d24fd33202aadcb
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G032082P05AtanShifted.lo = q11EdgeS004G032082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G032082P05AtanShifted.hi = q11EdgeS004G032082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G032082P05AtanValue_exact : atanI q11EdgeS004G032082P05AtanArgument = q11EdgeS004G032082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082P05AtanArgument q11EdgeS004G032082P05AtanMagnitude q11EdgeS004G032082P05AtanPositive q11EdgeS004G032082P05AtanValue
    q11EdgeS004G032082P05AtanMagnitude_exact q11EdgeS004G032082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P05AtanArgument = N3.frac (192149899655433262597) (194086861806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (194086861806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194086861806249999999 rfl
  have hInt7 : (0 : Int) * 194086861806250000000 ≤ (192149899655433262597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192149899655433262597 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P05AtanPositive.lo = N3.frac (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2691e253f814f8ea
  have hBridge10 : q11EdgeS004G032082P05AtanPositive.hi = N3.frac (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d24fd33202aadcb
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (858040451792 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 348043987994107363817869877324650865462938804327214765166749126802460222925402908171658968488278075345483221986263787457923669982413992814755829689057543750197710005706162176 rfl
  have hInt13 : (1278526841655403621111232989377210004996866548434949613712470498259076655916354669843236089594877445687744044285346541787488728075019495757319631436977043303358763696224011901 : Int) * 1099511627776 < ((858040451792 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1290288011257911642123731565937562510221490539717339161969638202929654742175136706547417712720836955308535563419580028082189566918801646408435098369425144249802289994293837823 rfl
  have hBridge14 : (rdn q11EdgeS004G032082P05AtanPositive.lo) = N3.frac (858040451792) 1099511627776 := root129_rdn_cert (858040451792 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((858040451795 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 490502574591159669195553099691177634315192986010813344479210551042178007790702993056300923528181995933196171227305456819883099921476174027838644928974057228616121613302104063 rfl
  have hInt17 : (1278526841658513294987094588964998888678009085169265115738483977479336667053810498741351649121730108178615973817910851089497432783408569527461374753011546554786506321059838339 : Int) * 1099511627776 ≤ (858040451795 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1147829424660859336746048343571035741369236358033740582657176778689936957309836621662775757680933034720822614178538358720230136979739465195352283129508630771383878386697895936 rfl
  have hBridge18 : (rup q11EdgeS004G032082P05AtanPositive.hi) = N3.frac (858040451795) 1099511627776 := root129_rup_cert (858040451795 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082P05AtanValue.lo = N3.frac (53627528237) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G032082P05AtanValue.hi = N3.frac (858040451795) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (858040451792 : Int) * 68719476736 = (53627528237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082P05AtanPositive.lo) = q11EdgeS004G032082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (858040451795 : Int) * 1099511627776 = (858040451795 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082P05AtanPositive.hi) = q11EdgeS004G032082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082P05 : EV := ⟨⟨((92741052055 : Rat) / 1099511627776), ((23185263015 : Rat) / 274877906944)⟩, ⟨((660848940631 : Rat) / 2199023255552), ((660848940633 : Rat) / 2199023255552)⟩, ⟨((53627528237 : Rat) / 68719476736), ((858040451795 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G032082P05AtU_exact : edge q11EdgeS004G032082P05U q11EdgeS004G032082Y = q11EdgeS004G032082P05 := by
  refine q11Edge082_exact q11EdgeS004G032082P05U q11EdgeS004G032082Y q11EdgeS004G032082P05LogArgument q11EdgeS004G032082P05AtanArgument q11EdgeS004G032082P05LogValue q11EdgeS004G032082P05AtanValue q11EdgeS004G032082P05
    q11EdgeS004G032082P05LogArgument_exact q11EdgeS004G032082P05AtanArgument_exact q11EdgeS004G032082P05LogValue_exact q11EdgeS004G032082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P05U = N3.frac (192149899655433262597) (202222834904961702500) := rfl
  have hBridge5 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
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
  have hInt17 : 0 < (202222834904961702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202222834904961702499 rfl
  have hInt18 : (0 : Int) * 202222834904961702500 ≤ (192149899655433262597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192149899655433262597 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082P05LogValue.lo = N3.frac (660848940631) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G032082P05LogValue.hi = N3.frac (660848940633) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (660848940631 : Int) * (2199023255552 : Int) = (660848940631 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.lo) = N3.frac (660848940631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (660848940633 : Int) * (2199023255552 : Int) = (660848940633 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.hi) = N3.frac (660848940633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082P05AtanValue.lo = N3.frac (53627528237) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G032082P05AtanValue.hi = N3.frac (858040451795) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((660848940631 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1538174314921 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1538174314921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (192149899655433262597 : Int) * (-1538174314921 : Int) * (444692716759663503549430497280000 : Int) = (-295560040264634952650576368309837 : Int) * 202222834904961702500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.lo) - (1 : Rat))) = N3.frac (-295560040264634952650576368309837) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (173708092484243556073996288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (53627528237 : Int) * (173708092484243556073996288 : Int) = (130104983274317358726015625 : Int) * 80889133961984681 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082P05AtanValue.lo) = N3.frac (130104983274317358726015625) (173708092484243556073996288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (173708092484243556073996288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-295560040264634952650576368309837 : Int) * 173708092484243556073996288 + (130104983274317358726015625 : Int) * 444692716759663503549430497280000) * (444692716759663503549430497280000 : Int) = (37508716917617485688023631690163 : Int) * 444692716759663503549430497280000 * 173708092484243556073996288 := rfl
  have hBridge57 : ((q11EdgeS004G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P05AtanValue.lo)) = N3.frac (37508716917617485688023631690163) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((660848940633 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1538174314919 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1538174314919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (202222834904961702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (192149899655433262597 : Int) * (-1538174314919 : Int) * (444692716759663503549430497280000 : Int) = (-295560040264250652851265501784643 : Int) * 202222834904961702500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.hi) - (1 : Rat))) = N3.frac (-295560040264250652851265501784643) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (858040451795 : Int) * (2779329479747896897183940608 : Int) = (2081679732396355996933984375 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082P05AtanValue.hi) = N3.frac (2081679732396355996933984375) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-295560040264250652851265501784643 : Int) * 2779329479747896897183940608 + (2081679732396355996933984375 : Int) * 444692716759663503549430497280000) * (444692716759663503549430497280000 : Int) = (37508716919166306658171998215357 : Int) * 444692716759663503549430497280000 * 2779329479747896897183940608 := rfl
  have hBridge77 : ((q11EdgeS004G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P05AtanValue.hi)) = N3.frac (37508716919166306658171998215357) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (444692716759663503549430497280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (92741052055 : Int) * 444692716759663503549430497280000 ≤ (37508716917617485688023631690163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 391467073597835574157202306367488 rfl
  have hInt80 : (37508716917617485688023631690163 : Int) * 1099511627776 < ((92741052055 : Int)+1) * 444692716759663503549430497280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53225643161827929392228190912511 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P05AtanValue.lo))) = N3.frac (92741052055) 1099511627776 := root129_rdn_cert (92741052055 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (444692716759663503549430497280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((92741052060 : Int)-1) * 444692716759663503549430497280000 < (37508716919166306658171998215357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315642872580615542303004171436031 rfl
  have hInt84 : (37508716919166306658171998215357 : Int) * 1099511627776 ≤ (92741052060 : Int) * 444692716759663503549430497280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129049844179047961246426325843968 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P05AtanValue.hi))) = N3.frac (92741052060) 1099511627776 := root129_rup_cert (92741052060 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082P05.g.lo = N3.frac (92741052055) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (92741052055 : Int) * 1099511627776 = (92741052055 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P05AtanValue.lo))) = q11EdgeS004G032082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082P05.g.hi = N3.frac (23185263015) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (92741052060 : Int) * 274877906944 = (23185263015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P05AtanValue.hi))) = q11EdgeS004G032082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082P05.l.lo = N3.frac (660848940631) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (660848940631 : Int) * 2199023255552 = (660848940631 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.lo) = q11EdgeS004G032082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082P05.l.hi = N3.frac (660848940633) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (660848940633 : Int) * 2199023255552 = (660848940633 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P05LogValue.hi) = q11EdgeS004G032082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082P05.a.lo = N3.frac (53627528237) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (53627528237 : Int) * 68719476736 = (53627528237 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G032082P05AtanValue.lo = q11EdgeS004G032082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082P05.a.hi = N3.frac (858040451795) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (858040451795 : Int) * 1099511627776 = (858040451795 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G032082P05AtanValue.hi = q11EdgeS004G032082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082P05_exact : edge (q11EdgeS004G032082X - pinnedEdge 5) q11EdgeS004G032082Y = q11EdgeS004G032082P05 := by
  rw [q11EdgeS004G032082P05U_exact]
  exact q11EdgeS004G032082P05AtU_exact

end Li2Lean.P0.Q11Data
end
