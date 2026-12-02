/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G033.Coordinates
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
def q11EdgeS004G033082P07U : Rat := ((34521736770521953307 : Rat) / 51243295741435105625)
def q11EdgeS004G033082P07LogArgument : Rat := ((3686957768546169900993683838284688236249 : Rat) / 2625875358444181231522084603154906640625)
def q11EdgeS004G033082P07AtanArgument : Rat := ((34521736770521953307 : Rat) / 49952051598437500000)
theorem q11EdgeS004G033082P07U_exact : q11EdgeS004G033082X - pinnedEdge 7 = q11EdgeS004G033082P07U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51243295741435105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 32 - (36 : Int) * 409946365931480845000) * (51243295741435105625 : Int) = (34521736770521953307 : Int) * 409946365931480845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G033082X - pinnedEdge 7) = N3.frac (34521736770521953307) (51243295741435105625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082P07U = N3.frac (34521736770521953307) (51243295741435105625) := rfl
  have hInt9 : (51243295741435105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (51243295741435105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34521736770521953307 : Int) * 51243295741435105625 = (34521736770521953307 : Int) * 51243295741435105625 := rfl
  have hBridge12 : (q11EdgeS004G033082X - pinnedEdge 7) = q11EdgeS004G033082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082P07LogArgument_exact : q11EdgeS004G033082P07U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082P07LogArgument := by
  have hBridge1 : q11EdgeS004G033082P07U = N3.frac (34521736770521953307) (51243295741435105625) := rfl
  have hInt2 : (51243295741435105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (51243295741435105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2625875358444181231522084603154906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34521736770521953307 : Int) * (34521736770521953307 : Int) * (2625875358444181231522084603154906640625 : Int) = (1191750309653207502241242432034688236249 : Int) * 51243295741435105625 * 51243295741435105625 := rfl
  have hBridge6 : (q11EdgeS004G033082P07U * q11EdgeS004G033082P07U) = N3.frac (1191750309653207502241242432034688236249) (2625875358444181231522084603154906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07U ^ 2) = (q11EdgeS004G033082P07U * q11EdgeS004G033082P07U) := pow_two q11EdgeS004G033082P07U
  have hBridge8 : (q11EdgeS004G033082P07U ^ 2) = N3.frac (1191750309653207502241242432034688236249) (2625875358444181231522084603154906640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt10 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79923282557500000 : Int) * (79923282557500000 : Int) * (6722240917617103952696536584076561 : Int) = (6387731094765983740806250000000000 : Int) * 81989273186296169 * 81989273186296169 := rfl
  have hBridge14 : (q11EdgeS004G033082Y * q11EdgeS004G033082Y) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G033082Y ^ 2) = (q11EdgeS004G033082Y * q11EdgeS004G033082Y) := pow_two q11EdgeS004G033082Y
  have hBridge16 : (q11EdgeS004G033082Y ^ 2) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := hBridge15.trans hBridge14
  have hInt17 : (2625875358444181231522084603154906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2625875358444181231522084603154906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1191750309653207502241242432034688236249 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 2625875358444181231522084603154906640625) * (2625875358444181231522084603154906640625 : Int) = (3686957768546169900993683838284688236249 : Int) * 2625875358444181231522084603154906640625 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082P07U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (3686957768546169900993683838284688236249) (2625875358444181231522084603154906640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082P07LogArgument = N3.frac (3686957768546169900993683838284688236249) (2625875358444181231522084603154906640625) := rfl
  have hInt23 : (2625875358444181231522084603154906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2625875358444181231522084603154906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3686957768546169900993683838284688236249 : Int) * 2625875358444181231522084603154906640625 = (3686957768546169900993683838284688236249 : Int) * 2625875358444181231522084603154906640625 := rfl
  have hBridge26 : ((q11EdgeS004G033082P07U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082P07AtanArgument_exact : q11EdgeS004G033082P07U / q11EdgeS004G033082Y = q11EdgeS004G033082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G033082P07U = N3.frac (34521736770521953307) (51243295741435105625) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (51243295741435105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49952051598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34521736770521953307 : Int) * 81989273186296169 * (49952051598437500000 : Int) = (34521736770521953307 : Int) * 51243295741435105625 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082P07U / q11EdgeS004G033082Y) = N3.frac (34521736770521953307) (49952051598437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082P07AtanArgument = N3.frac (34521736770521953307) (49952051598437500000) := rfl
  have hInt10 : (49952051598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49952051598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34521736770521953307 : Int) * 49952051598437500000 = (34521736770521953307 : Int) * 49952051598437500000 := rfl
  have hBridge13 : (q11EdgeS004G033082P07U / q11EdgeS004G033082Y) = q11EdgeS004G033082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082P07LogK : Int := 1
def q11EdgeS004G033082P07LogDown : Rat := ((385952528611 : Rat) / 549755813888)
def q11EdgeS004G033082P07LogUp : Rat := ((771905057223 : Rat) / 1099511627776)
def q11EdgeS004G033082P07LogY : Rat := ((-163803285277 : Rat) / 935708342499)
theorem q11EdgeS004G033082P07LogK_exact : logRed q11EdgeS004G033082P07LogArgument = q11EdgeS004G033082P07LogK := by
  have hBridge1 : q11EdgeS004G033082P07LogArgument = N3.frac (3686957768546169900993683838284688236249) (2625875358444181231522084603154906640625) := rfl
  have hInt2 : (2625875358444181231522084603154906640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1115484479867022726069505872107362154374 : Int) * 3686957768546169900993683838284688236249 + (-1566237390328832904928485405019585498597 : Int) * 2625875358444181231522084603154906640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082P07LogArgument.num = (3686957768546169900993683838284688236249 : Int) ∧ q11EdgeS004G033082P07LogArgument.den = (2625875358444181231522084603154906640625 : Nat) := N3.canonical hInt2 (1115484479867022726069505872107362154374) (-1566237390328832904928485405019585498597) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3686957768546169900993683838284688236249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3686957768546169900993683838284688236249 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3686957768546169900993683838284688236249 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2625875358444181231522084603154906640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2625875358444181231522084603154906640625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2625875358444181231522084603154906640625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2625875358444181231522084603154906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5251750716888362463044169206309813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3686957768546169900993683838284688236249 : Int) * 1 * (5251750716888362463044169206309813281250 : Int) = (3686957768546169900993683838284688236249 : Int) * 2625875358444181231522084603154906640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082P07LogArgument / pow2z (1 : Int)) = N3.frac (3686957768546169900993683838284688236249) (5251750716888362463044169206309813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5251750716888362463044169206309813281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5251750716888362463044169206309813281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3686957768546169900993683838284688236249 : Int) * 3 ≤ (4 : Int) * 5251750716888362463044169206309813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9946129561914940149195625310385188416253 rfl
  have hBridge42 : (q11EdgeS004G033082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5251750716888362463044169206309813281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5251750716888362463044169206309813281249 rfl
  have hInt45 : (2 : Int) * 5251750716888362463044169206309813281250 ≤ (3686957768546169900993683838284688236249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 557371871861784776892713102234438146247 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G033082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G033082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3686957768546169900993683838284688236249 : Int) - (Nat.log2 2625875358444181231522084603154906640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G033082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G033082P07LogDown_exact : rdn (q11EdgeS004G033082P07LogArgument / pow2z q11EdgeS004G033082P07LogK) = q11EdgeS004G033082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G033082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P07LogArgument = N3.frac (3686957768546169900993683838284688236249) (2625875358444181231522084603154906640625) := rfl
  have hInt10 : (2625875358444181231522084603154906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251750716888362463044169206309813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3686957768546169900993683838284688236249 : Int) * 1 * (5251750716888362463044169206309813281250 : Int) = (3686957768546169900993683838284688236249 : Int) * 2625875358444181231522084603154906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P07LogArgument / pow2z q11EdgeS004G033082P07LogK) = N3.frac (3686957768546169900993683838284688236249) (5251750716888362463044169206309813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5251750716888362463044169206309813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (771905057222 : Int) * 5251750716888362463044169206309813281250 ≤ (3686957768546169900993683838284688236249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176972029835785417074366011399608764724 rfl
  have hInt18 : (3686957768546169900993683838284688236249 : Int) * 1099511627776 < ((771905057222 : Int)+1) * 5251750716888362463044169206309813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5074778687052577045969803194910204516525 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082P07LogArgument / pow2z q11EdgeS004G033082P07LogK)) = N3.frac (771905057222) 1099511627776 := root129_rdn_cert (771905057222 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P07LogDown = N3.frac (385952528611) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (771905057222 : Int) * 549755813888 = (385952528611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082P07LogArgument / pow2z q11EdgeS004G033082P07LogK)) = q11EdgeS004G033082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P07LogUp_exact : rup (q11EdgeS004G033082P07LogArgument / pow2z q11EdgeS004G033082P07LogK) = q11EdgeS004G033082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G033082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P07LogArgument = N3.frac (3686957768546169900993683838284688236249) (2625875358444181231522084603154906640625) := rfl
  have hInt10 : (2625875358444181231522084603154906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251750716888362463044169206309813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3686957768546169900993683838284688236249 : Int) * 1 * (5251750716888362463044169206309813281250 : Int) = (3686957768546169900993683838284688236249 : Int) * 2625875358444181231522084603154906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P07LogArgument / pow2z q11EdgeS004G033082P07LogK) = N3.frac (3686957768546169900993683838284688236249) (5251750716888362463044169206309813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5251750716888362463044169206309813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((771905057223 : Int)-1) * 5251750716888362463044169206309813281250 < (3686957768546169900993683838284688236249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176972029835785417074366011399608764723 rfl
  have hInt18 : (3686957768546169900993683838284688236249 : Int) * 1099511627776 ≤ (771905057223 : Int) * 5251750716888362463044169206309813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5074778687052577045969803194910204516526 rfl
  have hBridge19 : (rup (q11EdgeS004G033082P07LogArgument / pow2z q11EdgeS004G033082P07LogK)) = N3.frac (771905057223) 1099511627776 := root129_rup_cert (771905057223 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P07LogUp = N3.frac (771905057223) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (771905057223 : Int) * 1099511627776 = (771905057223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082P07LogArgument / pow2z q11EdgeS004G033082P07LogK)) = q11EdgeS004G033082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P07LogY_exact : logCoordinate q11EdgeS004G033082P07LogDown = q11EdgeS004G033082P07LogY := by
  have hBridge1 : q11EdgeS004G033082P07LogDown = N3.frac (385952528611) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((385952528611 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-163803285277 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082P07LogDown - (1 : Rat)) = N3.frac (-163803285277) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((385952528611 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (935708342499 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082P07LogDown + (1 : Rat)) = N3.frac (935708342499) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-163803285277 : Int) * 549755813888 * (935708342499 : Int) = (-163803285277 : Int) * 549755813888 * (935708342499 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082P07LogDown - (1 : Rat)) / (q11EdgeS004G033082P07LogDown + (1 : Rat))) = N3.frac (-163803285277) (935708342499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082P07LogDown = ((q11EdgeS004G033082P07LogDown - (1 : Rat)) / (q11EdgeS004G033082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082P07LogDown = N3.frac (-163803285277) (935708342499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt23 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-163803285277 : Int) * 935708342499 = (-163803285277 : Int) * 935708342499 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082P07LogDown = q11EdgeS004G033082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082P07LogH0 : Rat := ((28593289033085270995834364579044265655074563006916436538833797407440117753252982673909823567204298947588313320904366274996 : Rat) / 28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055)
def q11EdgeS004G033082P07LogH1 : Rat := ((10976254711097672868419144682096068579661890767462130391928770162532892180911918080089254410511229 : Rat) / 32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055)
def q11EdgeS004G033082P07LogH2 : Rat := ((7548608027553619935387155523267023195580312989019257535910858133471608736 : Rat) / 36915240206121033949218072234428334836682774165361606538325730868903225055)
def q11EdgeS004G033082P07LogH3 : Rat := ((1234071043012307917932576720042510396291317807905 : Rat) / 8432467796514852250608129751884760223751045430011)
def q11EdgeS004G033082P07LogH4 : Rat := ((1096948307872480998879508 : Rat) / 9631051124444484785215011)
def q11EdgeS004G033082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P07LogP1 : Rat := ((26831516267538244966729 : Rat) / 875550102222225889565001)
def q11EdgeS004G033082P07LogP2 : Rat := ((719930265215169472450129782205495102316959441 : Rat) / 766587981501350204600739068353160020341004130001)
def q11EdgeS004G033082P07LogP3 : Rat := ((19316820622613942796855404636232925561341255358758291032133487438489 : Rat) / 671186185565836980894874040625969724303323166642938300696831470343695001)
def q11EdgeS004G033082P07LogP4 : Rat := ((518299586772784255688162168649655906274381022863382464388999837236601353416779251239032481 : Rat) / 587657133382314443488986974686542795226399443791292043317441466857161608994755336717738908260001)
def q11EdgeS004G033082P07LogP5 : Rat := ((13906763793952310933216582217642809748617672310444898067892167631531680786703529421139030637846358996761995324649 : Rat) / 514523263204505645217959053663495397432697744794811953749710611612186201130036673319553713619652149028929366271697825001)
def q11EdgeS004G033082P07LogP6 : Rat := ((373139558966243312642426599816487806402307502531328552402282404927073571304280567225953683966853817443292203027123539557530354558603121 : Rat) / 450490895694418154397668275714785312418490103411085712226572275984201885681188171639827952709877483841398082027511789384232485675089193712390001)
theorem q11EdgeS004G033082P07LogH6_exact : hsum (q11EdgeS004G033082P07LogY ^ 2) 6 0 = q11EdgeS004G033082P07LogH6 := by
  have hBridge1 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt2 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge6 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge8 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082P07LogH5_exact : hsum (q11EdgeS004G033082P07LogY ^ 2) 5 1 = q11EdgeS004G033082P07LogH5 := by
  have hBridge1 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt2 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge6 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge8 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26831516267538244966729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 875550102222225889565001 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH6)) = q11EdgeS004G033082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P07LogY ^ 2) 5 0 q11EdgeS004G033082P07LogH6 q11EdgeS004G033082P07LogH5 q11EdgeS004G033082P07LogH6_exact hBridge32
theorem q11EdgeS004G033082P07LogH4_exact : hsum (q11EdgeS004G033082P07LogY ^ 2) 4 2 = q11EdgeS004G033082P07LogH4 := by
  have hBridge1 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt2 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge6 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge8 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P07LogH4 = N3.frac (1096948307872480998879508) (9631051124444484785215011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9631051124444484785215011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26831516267538244966729 : Int) * (1 : Int) * (9631051124444484785215011 : Int) = (26831516267538244966729 : Int) * 875550102222225889565001 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH5) = N3.frac (26831516267538244966729) (9631051124444484785215011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9631051124444484785215011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9631051124444484785215011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9631051124444484785215011 + (26831516267538244966729 : Int) * 9) * (9631051124444484785215011 : Int) = (1096948307872480998879508 : Int) * 9 * 9631051124444484785215011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH5)) = N3.frac (1096948307872480998879508) (9631051124444484785215011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9631051124444484785215011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9631051124444484785215011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1096948307872480998879508 : Int) * 9631051124444484785215011 = (1096948307872480998879508 : Int) * 9631051124444484785215011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH5)) = q11EdgeS004G033082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P07LogY ^ 2) 4 1 q11EdgeS004G033082P07LogH5 q11EdgeS004G033082P07LogH4 q11EdgeS004G033082P07LogH5_exact hBridge32
theorem q11EdgeS004G033082P07LogH3_exact : hsum (q11EdgeS004G033082P07LogY ^ 2) 3 3 = q11EdgeS004G033082P07LogH3 := by
  have hBridge1 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt2 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge6 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge8 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P07LogH3 = N3.frac (1234071043012307917932576720042510396291317807905) (8432467796514852250608129751884760223751045430011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P07LogH4 = N3.frac (1096948307872480998879508) (9631051124444484785215011) := rfl
  have hInt19 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9631051124444484785215011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8432467796514852250608129751884760223751045430011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26831516267538244966729 : Int) * (1096948307872480998879508 : Int) * (8432467796514852250608129751884760223751045430011 : Int) = (29432786367329024988558184058973221469739889332 : Int) * 875550102222225889565001 * 9631051124444484785215011 := rfl
  have hBridge23 : ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH4) = N3.frac (29432786367329024988558184058973221469739889332) (8432467796514852250608129751884760223751045430011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8432467796514852250608129751884760223751045430011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8432467796514852250608129751884760223751045430011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8432467796514852250608129751884760223751045430011 + (29432786367329024988558184058973221469739889332 : Int) * 7) * (8432467796514852250608129751884760223751045430011 : Int) = (1234071043012307917932576720042510396291317807905 : Int) * 7 * 8432467796514852250608129751884760223751045430011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH4)) = N3.frac (1234071043012307917932576720042510396291317807905) (8432467796514852250608129751884760223751045430011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8432467796514852250608129751884760223751045430011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8432467796514852250608129751884760223751045430011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1234071043012307917932576720042510396291317807905 : Int) * 8432467796514852250608129751884760223751045430011 = (1234071043012307917932576720042510396291317807905 : Int) * 8432467796514852250608129751884760223751045430011 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH4)) = q11EdgeS004G033082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P07LogY ^ 2) 3 2 q11EdgeS004G033082P07LogH4 q11EdgeS004G033082P07LogH3 q11EdgeS004G033082P07LogH4_exact hBridge32
theorem q11EdgeS004G033082P07LogH2_exact : hsum (q11EdgeS004G033082P07LogY ^ 2) 2 4 = q11EdgeS004G033082P07LogH2 := by
  have hBridge1 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt2 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge6 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge8 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P07LogH2 = N3.frac (7548608027553619935387155523267023195580312989019257535910858133471608736) (36915240206121033949218072234428334836682774165361606538325730868903225055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P07LogH3 = N3.frac (1234071043012307917932576720042510396291317807905) (8432467796514852250608129751884760223751045430011) := rfl
  have hInt19 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8432467796514852250608129751884760223751045430011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7383048041224206789843614446885666967336554833072321307665146173780645011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26831516267538244966729 : Int) * (1234071043012307917932576720042510396291317807905 : Int) * (7383048041224206789843614446885666967336554833072321307665146173780645011 : Int) = (33111997265882629108708215276271245648751631189387245649142391938192745 : Int) * 875550102222225889565001 * 8432467796514852250608129751884760223751045430011 := rfl
  have hBridge23 : ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH3) = N3.frac (33111997265882629108708215276271245648751631189387245649142391938192745) (7383048041224206789843614446885666967336554833072321307665146173780645011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7383048041224206789843614446885666967336554833072321307665146173780645011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36915240206121033949218072234428334836682774165361606538325730868903225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7383048041224206789843614446885666967336554833072321307665146173780645011 + (33111997265882629108708215276271245648751631189387245649142391938192745 : Int) * 5) * (36915240206121033949218072234428334836682774165361606538325730868903225055 : Int) = (7548608027553619935387155523267023195580312989019257535910858133471608736 : Int) * 5 * 7383048041224206789843614446885666967336554833072321307665146173780645011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH3)) = N3.frac (7548608027553619935387155523267023195580312989019257535910858133471608736) (36915240206121033949218072234428334836682774165361606538325730868903225055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36915240206121033949218072234428334836682774165361606538325730868903225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36915240206121033949218072234428334836682774165361606538325730868903225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7548608027553619935387155523267023195580312989019257535910858133471608736 : Int) * 36915240206121033949218072234428334836682774165361606538325730868903225055 = (7548608027553619935387155523267023195580312989019257535910858133471608736 : Int) * 36915240206121033949218072234428334836682774165361606538325730868903225055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH3)) = q11EdgeS004G033082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P07LogY ^ 2) 2 3 q11EdgeS004G033082P07LogH3 q11EdgeS004G033082P07LogH2 q11EdgeS004G033082P07LogH3_exact hBridge32
theorem q11EdgeS004G033082P07LogH1_exact : hsum (q11EdgeS004G033082P07LogY ^ 2) 1 5 = q11EdgeS004G033082P07LogH1 := by
  have hBridge1 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt2 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge6 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge8 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P07LogH1 = N3.frac (10976254711097672868419144682096068579661890767462130391928770162532892180911918080089254410511229) (32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P07LogH2 = N3.frac (7548608027553619935387155523267023195580312989019257535910858133471608736) (36915240206121033949218072234428334836682774165361606538325730868903225055) := rfl
  have hInt19 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36915240206121033949218072234428334836682774165361606538325730868903225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26831516267538244966729 : Int) * (7548608027553619935387155523267023195580312989019257535910858133471608736 : Int) * (32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 : Int) = (202540599088574737787716812842784000511234297955109597775676603484929349341403573597374425744544 : Int) * 875550102222225889565001 * 36915240206121033949218072234428334836682774165361606538325730868903225055 := rfl
  have hBridge23 : ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH2) = N3.frac (202540599088574737787716812842784000511234297955109597775676603484929349341403573597374425744544) (32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 + (202540599088574737787716812842784000511234297955109597775676603484929349341403573597374425744544 : Int) * 3) * (32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 : Int) = (10976254711097672868419144682096068579661890767462130391928770162532892180911918080089254410511229 : Int) * 3 * 32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH2)) = N3.frac (10976254711097672868419144682096068579661890767462130391928770162532892180911918080089254410511229) (32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10976254711097672868419144682096068579661890767462130391928770162532892180911918080089254410511229 : Int) * 32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 = (10976254711097672868419144682096068579661890767462130391928770162532892180911918080089254410511229 : Int) * 32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH2)) = q11EdgeS004G033082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P07LogY ^ 2) 1 4 q11EdgeS004G033082P07LogH2 q11EdgeS004G033082P07LogH1 q11EdgeS004G033082P07LogH2_exact hBridge32
theorem q11EdgeS004G033082P07LogH0_exact : hsum (q11EdgeS004G033082P07LogY ^ 2) 0 6 = q11EdgeS004G033082P07LogH0 := by
  have hBridge1 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt2 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge6 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge8 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P07LogH0 = N3.frac (28593289033085270995834364579044265655074563006916436538833797407440117753252982673909823567204298947588313320904366274996) (28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P07LogH1 = N3.frac (10976254711097672868419144682096068579661890767462130391928770162532892180911918080089254410511229) (32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055) := rfl
  have hInt19 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26831516267538244966729 : Int) * (10976254711097672868419144682096068579661890767462130391928770162532892180911918080089254410511229 : Int) * (28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 : Int) = (294509556837460508846616627552018796276187043201779082599713768769876691100965641334369318123430750997198175960985899941 : Int) * 875550102222225889565001 * 32321142336027294391894283607759853737451969408521062382459280677143888494711543519475639954300055 := rfl
  have hBridge23 : ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH1) = N3.frac (294509556837460508846616627552018796276187043201779082599713768769876691100965641334369318123430750997198175960985899941) (28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 + (294509556837460508846616627552018796276187043201779082599713768769876691100965641334369318123430750997198175960985899941 : Int) * 1) * (28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 : Int) = (28593289033085270995834364579044265655074563006916436538833797407440117753252982673909823567204298947588313320904366274996 : Int) * 1 * 28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH1)) = N3.frac (28593289033085270995834364579044265655074563006916436538833797407440117753252982673909823567204298947588313320904366274996) (28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28593289033085270995834364579044265655074563006916436538833797407440117753252982673909823567204298947588313320904366274996 : Int) * 28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 = (28593289033085270995834364579044265655074563006916436538833797407440117753252982673909823567204298947588313320904366274996 : Int) * 28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P07LogY ^ 2) * q11EdgeS004G033082P07LogH1)) = q11EdgeS004G033082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P07LogY ^ 2) 0 5 q11EdgeS004G033082P07LogH1 q11EdgeS004G033082P07LogH0 q11EdgeS004G033082P07LogH1_exact hBridge32
theorem q11EdgeS004G033082P07LogP0_exact : (q11EdgeS004G033082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P07LogP0 := by
  have hBridge1 : q11EdgeS004G033082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082P07LogP1_exact : (q11EdgeS004G033082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P07LogP1 := by
  have hBridge1 : q11EdgeS004G033082P07LogP1 = N3.frac (26831516267538244966729) (875550102222225889565001) := rfl
  have hBridge2 : q11EdgeS004G033082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt4 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge8 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge10 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26831516267538244966729 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 1 * 875550102222225889565001 := rfl
  have hBridge15 : (q11EdgeS004G033082P07LogP0 * (q11EdgeS004G033082P07LogY ^ 2)) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26831516267538244966729 : Int) * 875550102222225889565001 = (26831516267538244966729 : Int) * 875550102222225889565001 := rfl
  have hBridge19 : (q11EdgeS004G033082P07LogP0 * (q11EdgeS004G033082P07LogY ^ 2)) = q11EdgeS004G033082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P07LogY ^ 2) 0 q11EdgeS004G033082P07LogP0 q11EdgeS004G033082P07LogP1 q11EdgeS004G033082P07LogP0_exact hBridge19
theorem q11EdgeS004G033082P07LogP2_exact : (q11EdgeS004G033082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P07LogP2 := by
  have hBridge1 : q11EdgeS004G033082P07LogP2 = N3.frac (719930265215169472450129782205495102316959441) (766587981501350204600739068353160020341004130001) := rfl
  have hBridge2 : q11EdgeS004G033082P07LogP1 = N3.frac (26831516267538244966729) (875550102222225889565001) := rfl
  have hBridge3 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt4 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge8 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge10 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge9.trans hBridge8
  have hInt11 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (766587981501350204600739068353160020341004130001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26831516267538244966729 : Int) * (26831516267538244966729 : Int) * (766587981501350204600739068353160020341004130001 : Int) = (719930265215169472450129782205495102316959441 : Int) * 875550102222225889565001 * 875550102222225889565001 := rfl
  have hBridge15 : (q11EdgeS004G033082P07LogP1 * (q11EdgeS004G033082P07LogY ^ 2)) = N3.frac (719930265215169472450129782205495102316959441) (766587981501350204600739068353160020341004130001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (766587981501350204600739068353160020341004130001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (766587981501350204600739068353160020341004130001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (719930265215169472450129782205495102316959441 : Int) * 766587981501350204600739068353160020341004130001 = (719930265215169472450129782205495102316959441 : Int) * 766587981501350204600739068353160020341004130001 := rfl
  have hBridge19 : (q11EdgeS004G033082P07LogP1 * (q11EdgeS004G033082P07LogY ^ 2)) = q11EdgeS004G033082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P07LogY ^ 2) 1 q11EdgeS004G033082P07LogP1 q11EdgeS004G033082P07LogP2 q11EdgeS004G033082P07LogP1_exact hBridge19
theorem q11EdgeS004G033082P07LogP3_exact : (q11EdgeS004G033082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P07LogP3 := by
  have hBridge1 : q11EdgeS004G033082P07LogP3 = N3.frac (19316820622613942796855404636232925561341255358758291032133487438489) (671186185565836980894874040625969724303323166642938300696831470343695001) := rfl
  have hBridge2 : q11EdgeS004G033082P07LogP2 = N3.frac (719930265215169472450129782205495102316959441) (766587981501350204600739068353160020341004130001) := rfl
  have hBridge3 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt4 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge8 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge10 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge9.trans hBridge8
  have hInt11 : (766587981501350204600739068353160020341004130001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671186185565836980894874040625969724303323166642938300696831470343695001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (719930265215169472450129782205495102316959441 : Int) * (26831516267538244966729 : Int) * (671186185565836980894874040625969724303323166642938300696831470343695001 : Int) = (19316820622613942796855404636232925561341255358758291032133487438489 : Int) * 766587981501350204600739068353160020341004130001 * 875550102222225889565001 := rfl
  have hBridge15 : (q11EdgeS004G033082P07LogP2 * (q11EdgeS004G033082P07LogY ^ 2)) = N3.frac (19316820622613942796855404636232925561341255358758291032133487438489) (671186185565836980894874040625969724303323166642938300696831470343695001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671186185565836980894874040625969724303323166642938300696831470343695001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671186185565836980894874040625969724303323166642938300696831470343695001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19316820622613942796855404636232925561341255358758291032133487438489 : Int) * 671186185565836980894874040625969724303323166642938300696831470343695001 = (19316820622613942796855404636232925561341255358758291032133487438489 : Int) * 671186185565836980894874040625969724303323166642938300696831470343695001 := rfl
  have hBridge19 : (q11EdgeS004G033082P07LogP2 * (q11EdgeS004G033082P07LogY ^ 2)) = q11EdgeS004G033082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P07LogY ^ 2) 2 q11EdgeS004G033082P07LogP2 q11EdgeS004G033082P07LogP3 q11EdgeS004G033082P07LogP2_exact hBridge19
theorem q11EdgeS004G033082P07LogP4_exact : (q11EdgeS004G033082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P07LogP4 := by
  have hBridge1 : q11EdgeS004G033082P07LogP4 = N3.frac (518299586772784255688162168649655906274381022863382464388999837236601353416779251239032481) (587657133382314443488986974686542795226399443791292043317441466857161608994755336717738908260001) := rfl
  have hBridge2 : q11EdgeS004G033082P07LogP3 = N3.frac (19316820622613942796855404636232925561341255358758291032133487438489) (671186185565836980894874040625969724303323166642938300696831470343695001) := rfl
  have hBridge3 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt4 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge8 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge10 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge9.trans hBridge8
  have hInt11 : (671186185565836980894874040625969724303323166642938300696831470343695001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (587657133382314443488986974686542795226399443791292043317441466857161608994755336717738908260001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19316820622613942796855404636232925561341255358758291032133487438489 : Int) * (26831516267538244966729 : Int) * (587657133382314443488986974686542795226399443791292043317441466857161608994755336717738908260001 : Int) = (518299586772784255688162168649655906274381022863382464388999837236601353416779251239032481 : Int) * 671186185565836980894874040625969724303323166642938300696831470343695001 * 875550102222225889565001 := rfl
  have hBridge15 : (q11EdgeS004G033082P07LogP3 * (q11EdgeS004G033082P07LogY ^ 2)) = N3.frac (518299586772784255688162168649655906274381022863382464388999837236601353416779251239032481) (587657133382314443488986974686542795226399443791292043317441466857161608994755336717738908260001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (587657133382314443488986974686542795226399443791292043317441466857161608994755336717738908260001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (587657133382314443488986974686542795226399443791292043317441466857161608994755336717738908260001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (518299586772784255688162168649655906274381022863382464388999837236601353416779251239032481 : Int) * 587657133382314443488986974686542795226399443791292043317441466857161608994755336717738908260001 = (518299586772784255688162168649655906274381022863382464388999837236601353416779251239032481 : Int) * 587657133382314443488986974686542795226399443791292043317441466857161608994755336717738908260001 := rfl
  have hBridge19 : (q11EdgeS004G033082P07LogP3 * (q11EdgeS004G033082P07LogY ^ 2)) = q11EdgeS004G033082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P07LogY ^ 2) 3 q11EdgeS004G033082P07LogP3 q11EdgeS004G033082P07LogP4 q11EdgeS004G033082P07LogP3_exact hBridge19
theorem q11EdgeS004G033082P07LogP5_exact : (q11EdgeS004G033082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P07LogP5 := by
  have hBridge1 : q11EdgeS004G033082P07LogP5 = N3.frac (13906763793952310933216582217642809748617672310444898067892167631531680786703529421139030637846358996761995324649) (514523263204505645217959053663495397432697744794811953749710611612186201130036673319553713619652149028929366271697825001) := rfl
  have hBridge2 : q11EdgeS004G033082P07LogP4 = N3.frac (518299586772784255688162168649655906274381022863382464388999837236601353416779251239032481) (587657133382314443488986974686542795226399443791292043317441466857161608994755336717738908260001) := rfl
  have hBridge3 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt4 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge8 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge10 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge9.trans hBridge8
  have hInt11 : (587657133382314443488986974686542795226399443791292043317441466857161608994755336717738908260001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (514523263204505645217959053663495397432697744794811953749710611612186201130036673319553713619652149028929366271697825001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (518299586772784255688162168649655906274381022863382464388999837236601353416779251239032481 : Int) * (26831516267538244966729 : Int) * (514523263204505645217959053663495397432697744794811953749710611612186201130036673319553713619652149028929366271697825001 : Int) = (13906763793952310933216582217642809748617672310444898067892167631531680786703529421139030637846358996761995324649 : Int) * 587657133382314443488986974686542795226399443791292043317441466857161608994755336717738908260001 * 875550102222225889565001 := rfl
  have hBridge15 : (q11EdgeS004G033082P07LogP4 * (q11EdgeS004G033082P07LogY ^ 2)) = N3.frac (13906763793952310933216582217642809748617672310444898067892167631531680786703529421139030637846358996761995324649) (514523263204505645217959053663495397432697744794811953749710611612186201130036673319553713619652149028929366271697825001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (514523263204505645217959053663495397432697744794811953749710611612186201130036673319553713619652149028929366271697825001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (514523263204505645217959053663495397432697744794811953749710611612186201130036673319553713619652149028929366271697825001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13906763793952310933216582217642809748617672310444898067892167631531680786703529421139030637846358996761995324649 : Int) * 514523263204505645217959053663495397432697744794811953749710611612186201130036673319553713619652149028929366271697825001 = (13906763793952310933216582217642809748617672310444898067892167631531680786703529421139030637846358996761995324649 : Int) * 514523263204505645217959053663495397432697744794811953749710611612186201130036673319553713619652149028929366271697825001 := rfl
  have hBridge19 : (q11EdgeS004G033082P07LogP4 * (q11EdgeS004G033082P07LogY ^ 2)) = q11EdgeS004G033082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P07LogY ^ 2) 4 q11EdgeS004G033082P07LogP4 q11EdgeS004G033082P07LogP5 q11EdgeS004G033082P07LogP4_exact hBridge19
theorem q11EdgeS004G033082P07LogP6_exact : (q11EdgeS004G033082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P07LogP6 := by
  have hBridge1 : q11EdgeS004G033082P07LogP6 = N3.frac (373139558966243312642426599816487806402307502531328552402282404927073571304280567225953683966853817443292203027123539557530354558603121) (450490895694418154397668275714785312418490103411085712226572275984201885681188171639827952709877483841398082027511789384232485675089193712390001) := rfl
  have hBridge2 : q11EdgeS004G033082P07LogP5 = N3.frac (13906763793952310933216582217642809748617672310444898067892167631531680786703529421139030637846358996761995324649) (514523263204505645217959053663495397432697744794811953749710611612186201130036673319553713619652149028929366271697825001) := rfl
  have hBridge3 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hInt4 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge8 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge10 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge9.trans hBridge8
  have hInt11 : (514523263204505645217959053663495397432697744794811953749710611612186201130036673319553713619652149028929366271697825001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (450490895694418154397668275714785312418490103411085712226572275984201885681188171639827952709877483841398082027511789384232485675089193712390001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13906763793952310933216582217642809748617672310444898067892167631531680786703529421139030637846358996761995324649 : Int) * (26831516267538244966729 : Int) * (450490895694418154397668275714785312418490103411085712226572275984201885681188171639827952709877483841398082027511789384232485675089193712390001 : Int) = (373139558966243312642426599816487806402307502531328552402282404927073571304280567225953683966853817443292203027123539557530354558603121 : Int) * 514523263204505645217959053663495397432697744794811953749710611612186201130036673319553713619652149028929366271697825001 * 875550102222225889565001 := rfl
  have hBridge15 : (q11EdgeS004G033082P07LogP5 * (q11EdgeS004G033082P07LogY ^ 2)) = N3.frac (373139558966243312642426599816487806402307502531328552402282404927073571304280567225953683966853817443292203027123539557530354558603121) (450490895694418154397668275714785312418490103411085712226572275984201885681188171639827952709877483841398082027511789384232485675089193712390001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (450490895694418154397668275714785312418490103411085712226572275984201885681188171639827952709877483841398082027511789384232485675089193712390001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (450490895694418154397668275714785312418490103411085712226572275984201885681188171639827952709877483841398082027511789384232485675089193712390001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (373139558966243312642426599816487806402307502531328552402282404927073571304280567225953683966853817443292203027123539557530354558603121 : Int) * 450490895694418154397668275714785312418490103411085712226572275984201885681188171639827952709877483841398082027511789384232485675089193712390001 = (373139558966243312642426599816487806402307502531328552402282404927073571304280567225953683966853817443292203027123539557530354558603121 : Int) * 450490895694418154397668275714785312418490103411085712226572275984201885681188171639827952709877483841398082027511789384232485675089193712390001 := rfl
  have hBridge19 : (q11EdgeS004G033082P07LogP5 * (q11EdgeS004G033082P07LogY ^ 2)) = q11EdgeS004G033082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P07LogY ^ 2) 5 q11EdgeS004G033082P07LogP5 q11EdgeS004G033082P07LogP6 q11EdgeS004G033082P07LogP5_exact hBridge19
def q11EdgeS004G033082P07LogPositive : QI := ⟨((186580171253 : Rat) / 549755813888), ((186580171583 : Rat) / 549755813888)⟩
theorem q11EdgeS004G033082P07LogPositive_exact : logPos q11EdgeS004G033082P07LogArgument q11EdgeS004G033082P07LogK = q11EdgeS004G033082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082P07LogArgument q11EdgeS004G033082P07LogK q11EdgeS004G033082P07LogDown q11EdgeS004G033082P07LogUp q11EdgeS004G033082P07LogY q11EdgeS004G033082P07LogH0 q11EdgeS004G033082P07LogP6 q11EdgeS004G033082P07LogPositive
    q11EdgeS004G033082P07LogDown_exact q11EdgeS004G033082P07LogUp_exact q11EdgeS004G033082P07LogY_exact q11EdgeS004G033082P07LogH0_exact q11EdgeS004G033082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P07LogDown = N3.frac (385952528611) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G033082P07LogUp = N3.frac (771905057223) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082P07LogY = N3.frac (-163803285277) (935708342499) := rfl
  have hBridge7 : q11EdgeS004G033082P07LogH0 = N3.frac (28593289033085270995834364579044265655074563006916436538833797407440117753252982673909823567204298947588313320904366274996) (28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055) := rfl
  have hBridge8 : q11EdgeS004G033082P07LogP6 = N3.frac (373139558966243312642426599816487806402307502531328552402282404927073571304280567225953683966853817443292203027123539557530354558603121) (450490895694418154397668275714785312418490103411085712226572275984201885681188171639827952709877483841398082027511789384232485675089193712390001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (385952528611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385952528610 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (935708342499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935708342498 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-163803285277 : Int) * 1 < (0 : Int) * 935708342499 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163803285276 rfl
  have hBridge16 : q11EdgeS004G033082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G033082P07LogY) = N3.frac (163803285277) (935708342499) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-163803285277) (935708342499))
  have hInt18 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-163803285277 : Int) * (28593289033085270995834364579044265655074563006916436538833797407440117753252982673909823567204298947588313320904366274996 : Int) * (26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445 : Int) = (-4683674680494182136397510299781211863109151926928043978470859005620136610630570615685589094751503561852599358055357156578067620033892 : Int) * 935708342499 * 28298779476247810486987747951492246858798375963714657456234083638670241062152017032575454249080868196591115144943380375055 := rfl
  have hBridge22 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogH0) = N3.frac (-4683674680494182136397510299781211863109151926928043978470859005620136610630570615685589094751503561852599358055357156578067620033892) (26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4683674680494182136397510299781211863109151926928043978470859005620136610630570615685589094751503561852599358055357156578067620033892 : Int) * (26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445 : Int) = (-9367349360988364272795020599562423726218303853856087956941718011240273221261141231371178189503007123705198716110714313156135240067784 : Int) * 1 * 26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogH0)) = N3.frac (-9367349360988364272795020599562423726218303853856087956941718011240273221261141231371178189503007123705198716110714313156135240067784) (26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (450490895694418154397668275714785312418490103411085712226572275984201885681188171639827952709877483841398082027511789384232485675089193712390001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (421528089321113906857656849979517099150735255703022117809546843105403530360134865630027732443688015830595254732800697761901763016308470502606780355570952499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163803285277 : Int) * (373139558966243312642426599816487806402307502531328552402282404927073571304280567225953683966853817443292203027123539557530354558603121 : Int) * (421528089321113906857656849979517099150735255703022117809546843105403530360134865630027732443688015830595254732800697761901763016308470502606780355570952499 : Int) = (61121485625481516553760905023273268000309122868216610498966508440187062581122270724560267813211656870820071502521720118864139021349824443785549517 : Int) * 935708342499 * 450490895694418154397668275714785312418490103411085712226572275984201885681188171639827952709877483841398082027511789384232485675089193712390001 := rfl
  have hBridge32 : ((-q11EdgeS004G033082P07LogY) * q11EdgeS004G033082P07LogP6) = N3.frac (61121485625481516553760905023273268000309122868216610498966508440187062581122270724560267813211656870820071502521720118864139021349824443785549517) (421528089321113906857656849979517099150735255703022117809546843105403530360134865630027732443688015830595254732800697761901763016308470502606780355570952499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (935708342499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-163803285277 : Int) * (-163803285277 : Int) * (875550102222225889565001 : Int) = (26831516267538244966729 : Int) * 935708342499 * 935708342499 := rfl
  have hBridge37 : (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) = N3.frac (26831516267538244966729) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G033082P07LogY ^ 2) = (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogY) := pow_two q11EdgeS004G033082P07LogY
  have hBridge39 : (q11EdgeS004G033082P07LogY ^ 2) = N3.frac (26831516267538244966729) (875550102222225889565001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 875550102222225889565001 - (26831516267538244966729 : Int) * 1) * (875550102222225889565001 : Int) = (848718585954687644598272 : Int) * 1 * 875550102222225889565001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G033082P07LogY ^ 2)) = N3.frac (848718585954687644598272) (875550102222225889565001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (421528089321113906857656849979517099150735255703022117809546843105403530360134865630027732443688015830595254732800697761901763016308470502606780355570952499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (875550102222225889565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (408610224589972457947557969585612746856194735356294882049841945906554210609560391434099852874357597194710916770665293585858318418274639151982341934681161728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (848718585954687644598272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (61121485625481516553760905023273268000309122868216610498966508440187062581122270724560267813211656870820071502521720118864139021349824443785549517 : Int) * 875550102222225889565001 * (408610224589972457947557969585612746856194735356294882049841945906554210609560391434099852874357597194710916770665293585858318418274639151982341934681161728 : Int) = (61121485625481516553760905023273268000309122868216610498966508440187062581122270724560267813211656870820071502521720118864139021349824443785549517 : Int) * 421528089321113906857656849979517099150735255703022117809546843105403530360134865630027732443688015830595254732800697761901763016308470502606780355570952499 * (848718585954687644598272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G033082P07LogY) * q11EdgeS004G033082P07LogP6) / ((1 : Rat) - (q11EdgeS004G033082P07LogY ^ 2))) = N3.frac (61121485625481516553760905023273268000309122868216610498966508440187062581122270724560267813211656870820071502521720118864139021349824443785549517) (408610224589972457947557969585612746856194735356294882049841945906554210609560391434099852874357597194710916770665293585858318418274639151982341934681161728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (408610224589972457947557969585612746856194735356294882049841945906554210609560391434099852874357597194710916770665293585858318418274639151982341934681161728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (204305112294986228973778984792806373428097367678147441024920972953277105304780195717049926437178798597355458385332646792929159209137319575991170967340580864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (61121485625481516553760905023273268000309122868216610498966508440187062581122270724560267813211656870820071502521720118864139021349824443785549517 : Int) * (204305112294986228973778984792806373428097367678147441024920972953277105304780195717049926437178798597355458385332646792929159209137319575991170967340580864 : Int) = (61121485625481516553760905023273268000309122868216610498966508440187062581122270724560267813211656870820071502521720118864139021349824443785549517 : Int) * 1 * 408610224589972457947557969585612746856194735356294882049841945906554210609560391434099852874357597194710916770665293585858318418274639151982341934681161728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G033082P07LogY) * q11EdgeS004G033082P07LogP6) / ((1 : Rat) - (q11EdgeS004G033082P07LogY ^ 2)))) = N3.frac (61121485625481516553760905023273268000309122868216610498966508440187062581122270724560267813211656870820071502521720118864139021349824443785549517) (204305112294986228973778984792806373428097367678147441024920972953277105304780195717049926437178798597355458385332646792929159209137319575991170967340580864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G033082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G033082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G033082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G033082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((771905057223 : Int) * 549755813888 - (385952528611 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G033082P07LogUp - q11EdgeS004G033082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (771905057222 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (385952528611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (771905057222 : Int) = (1 : Int) * 1099511627776 * (385952528611 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G033082P07LogUp - q11EdgeS004G033082P07LogDown) / q11EdgeS004G033082P07LogDown) = N3.frac (1) (771905057222) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (204305112294986228973778984792806373428097367678147441024920972953277105304780195717049926437178798597355458385332646792929159209137319575991170967340580864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11236781176224242593557844163604350538545355222298109256370653512430240791762910764437745954044833922854550211193295573611103756502552576679514403203731947520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9367349360988364272795020599562423726218303853856087956941718011240273221261141231371178189503007123705198716110714313156135240067784 : Int) * 204305112294986228973778984792806373428097367678147441024920972953277105304780195717049926437178798597355458385332646792929159209137319575991170967340580864 - (61121485625481516553760905023273268000309122868216610498966508440187062581122270724560267813211656870820071502521720118864139021349824443785549517 : Int) * 26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445) * (11236781176224242593557844163604350538545355222298109256370653512430240791762910764437745954044833922854550211193295573611103756502552576679514403203731947520 : Int) = (-3975121755262477421722610267562926808993913015116626591700504501389413189710751031420392057019419000372493693453592905613715267581559231480177569211569858059 : Int) * 26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445 * 204305112294986228973778984792806373428097367678147441024920972953277105304780195717049926437178798597355458385332646792929159209137319575991170967340580864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P07LogY) * q11EdgeS004G033082P07LogP6) / ((1 : Rat) - (q11EdgeS004G033082P07LogY ^ 2))))) = N3.frac (-3975121755262477421722610267562926808993913015116626591700504501389413189710751031420392057019419000372493693453592905613715267581559231480177569211569858059) (11236781176224242593557844163604350538545355222298109256370653512430240791762910764437745954044833922854550211193295573611103756502552576679514403203731947520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G033082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11236781176224242593557844163604350538545355222298109256370653512430240791762910764437745954044833922854550211193295573611103756502552576679514403203731947520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1071622960684227237087044159279284528593574068288622785222115851634048537422457767909788699535830871854262372130708272324667335176711328189803543396352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3975121755262477421722610267562926808993913015116626591700504501389413189710751031420392057019419000372493693453592905613715267581559231480177569211569858059 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 11236781176224242593557844163604350538545355222298109256370653512430240791762910764437745954044833922854550211193295573611103756502552576679514403203731947520) * (1071622960684227237087044159279284528593574068288622785222115851634048537422457767909788699535830871854262372130708272324667335176711328189803543396352000000000000000000000 : Int) = (363695281563417653294553785719404699669569672736233756420383703315853168609326060229565998981554115781226132319127405360631590336532377510898059028396722582589890960999909 : Int) * 11236781176224242593557844163604350538545355222298109256370653512430240791762910764437745954044833922854550211193295573611103756502552576679514403203731947520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P07LogY) * q11EdgeS004G033082P07LogP6) / ((1 : Rat) - (q11EdgeS004G033082P07LogY ^ 2))))) + ((q11EdgeS004G033082P07LogK : Rat) * L2.lo)) = N3.frac (363695281563417653294553785719404699669569672736233756420383703315853168609326060229565998981554115781226132319127405360631590336532377510898059028396722582589890960999909) (1071622960684227237087044159279284528593574068288622785222115851634048537422457767909788699535830871854262372130708272324667335176711328189803543396352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (204305112294986228973778984792806373428097367678147441024920972953277105304780195717049926437178798597355458385332646792929159209137319575991170967340580864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3745593725408080864519281387868116846181785074099369752123551170810080263920970254812581984681611307618183403731098524537034585500850858893171467734577315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9367349360988364272795020599562423726218303853856087956941718011240273221261141231371178189503007123705198716110714313156135240067784 : Int) * 204305112294986228973778984792806373428097367678147441024920972953277105304780195717049926437178798597355458385332646792929159209137319575991170967340580864 + (61121485625481516553760905023273268000309122868216610498966508440187062581122270724560267813211656870820071502521720118864139021349824443785549517 : Int) * 26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445) * (3745593725408080864519281387868116846181785074099369752123551170810080263920970254812581984681611307618183403731098524537034585500850858893171467734577315840 : Int) = (-1325040582846371334306547815549742418811284511694207692065559115501032420430058049165647425772596513639737145887795013445442018168834646377232293465053137063 : Int) * 26479404038464558090557175643011592961895567667840483895364346036090266084703033099520794784559465874444155634305026591944799015962445 * 204305112294986228973778984792806373428097367678147441024920972953277105304780195717049926437178798597355458385332646792929159209137319575991170967340580864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P07LogY) * q11EdgeS004G033082P07LogP6) / ((1 : Rat) - (q11EdgeS004G033082P07LogY ^ 2))))) = N3.frac (-1325040582846371334306547815549742418811284511694207692065559115501032420430058049165647425772596513639737145887795013445442018168834646377232293465053137063) (3745593725408080864519281387868116846181785074099369752123551170810080263920970254812581984681611307618183403731098524537034585500850858893171467734577315840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3745593725408080864519281387868116846181785074099369752123551170810080263920970254812581984681611307618183403731098524537034585500850858893171467734577315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (771905057222 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3745593725408080864519281387868116846181785074099369752123551170810080263920970254812581984681611307618183403731098524537034585500850858893171467734577315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1325040582846371334306547815549742418811284511694207692065559115501032420430058049165647425772596513639737145887795013445442018168834646377232293465053137063 : Int) * 771905057222 + (1 : Int) * 3745593725408080864519281387868116846181785074099369752123551170810080263920970254812581984681611307618183403731098524537034585500850858893171467734577315840) * (3745593725408080864519281387868116846181785074099369752123551170810080263920970254812581984681611307618183403731098524537034585500850858893171467734577315840 : Int) = (-1325040582841518932200402723152770247043610375684812268607394641078615159534935492214703959403126761026548440962015143978661251239733281094635954980180658343 : Int) * 3745593725408080864519281387868116846181785074099369752123551170810080263920970254812581984681611307618183403731098524537034585500850858893171467734577315840 * 771905057222 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P07LogY) * q11EdgeS004G033082P07LogP6) / ((1 : Rat) - (q11EdgeS004G033082P07LogY ^ 2))))) + ((q11EdgeS004G033082P07LogUp - q11EdgeS004G033082P07LogDown) / q11EdgeS004G033082P07LogDown)) = N3.frac (-1325040582841518932200402723152770247043610375684812268607394641078615159534935492214703959403126761026548440962015143978661251239733281094635954980180658343) (3745593725408080864519281387868116846181785074099369752123551170810080263920970254812581984681611307618183403731098524537034585500850858893171467734577315840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G033082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3745593725408080864519281387868116846181785074099369752123551170810080263920970254812581984681611307618183403731098524537034585500850858893171467734577315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (357207653561409079029014719759761509531191356096207595074038617211349512474152589303262899845276957284754124043569424108222445058903776063267847798784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1325040582841518932200402723152770247043610375684812268607394641078615159534935492214703959403126761026548440962015143978661251239733281094635954980180658343 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3745593725408080864519281387868116846181785074099369752123551170810080263920970254812581984681611307618183403731098524537034585500850858893171467734577315840) * (357207653561409079029014719759761509531191356096207595074038617211349512474152589303262899845276957284754124043569424108222445058903776063267847798784000000000000000000000 : Int) = (121231760735331945970615996787578116546116721592473494534157707031793795955633864008632799437288364192690399352652412720835443139417979767435558302088790047782176000163337 : Int) * 3745593725408080864519281387868116846181785074099369752123551170810080263920970254812581984681611307618183403731098524537034585500850858893171467734577315840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P07LogY) * q11EdgeS004G033082P07LogP6) / ((1 : Rat) - (q11EdgeS004G033082P07LogY ^ 2))))) + ((q11EdgeS004G033082P07LogUp - q11EdgeS004G033082P07LogDown) / q11EdgeS004G033082P07LogDown)) + ((q11EdgeS004G033082P07LogK : Rat) * L2.hi)) = N3.frac (121231760735331945970615996787578116546116721592473494534157707031793795955633864008632799437288364192690399352652412720835443139417979767435558302088790047782176000163337) (357207653561409079029014719759761509531191356096207595074038617211349512474152589303262899845276957284754124043569424108222445058903776063267847798784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1071622960684227237087044159279284528593574068288622785222115851634048537422457767909788699535830871854262372130708272324667335176711328189803543396352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (373160342506 : Int) * 1071622960684227237087044159279284528593574068288622785222115851634048537422457767909788699535830871854262372130708272324667335176711328189803543396352000000000000000000000 ≤ (363695281563417653294553785719404699669569672736233756420383703315853168609326060229565998981554115781226132319127405360631590336532377510898059028396722582589890960999909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23978244293377920121131722788110410397673620894750097543334087854783607810120953353152680423172547069407466959044571316404774337596831276266623348797608371358877177872384 rfl
  have hInt115 : (363695281563417653294553785719404699669569672736233756420383703315853168609326060229565998981554115781226132319127405360631590336532377510898059028396722582589890960999909 : Int) * 1099511627776 < ((373160342506 : Int)+1) * 1071622960684227237087044159279284528593574068288622785222115851634048537422457767909788699535830871854262372130708272324667335176711328189803543396352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047644716390849316965912436491174118195900447393872687678781763779264929612336814556636019112658324784854905171663701008262560839114496913536920047554391628641122822127615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P07LogY) * q11EdgeS004G033082P07LogP6) / ((1 : Rat) - (q11EdgeS004G033082P07LogY ^ 2))))) + ((q11EdgeS004G033082P07LogK : Rat) * L2.lo))) = N3.frac (373160342506) 1099511627776 := root129_rdn_cert (373160342506 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (357207653561409079029014719759761509531191356096207595074038617211349512474152589303262899845276957284754124043569424108222445058903776063267847798784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((373160343166 : Int)-1) * 357207653561409079029014719759761509531191356096207595074038617211349512474152589303262899845276957284754124043569424108222445058903776063267847798784000000000000000000000 < (121231760735331945970615996787578116546116721592473494534157707031793795955633864008632799437288364192690399352652412720835443139417979767435558302088790047782176000163337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115544298431941075945890565159250817690597952479165310574058568746766877021577865080091360163437562295007262093835460519862928851161790007768976607929152618911506746048511 rfl
  have hInt119 : (121231760735331945970615996787578116546116721592473494534157707031793795955633864008632799437288364192690399352652412720835443139417979767435558302088790047782176000163337 : Int) * 1099511627776 ≤ (373160343166 : Int) * 357207653561409079029014719759761509531191356096207595074038617211349512474152589303262899845276957284754124043569424108222445058903776063267847798784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241663355129468003083124154600510691840593403617042284499980048464582635452574724223171539681839394989746861949733963588359516207741986055498871190854847381088493253951488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P07LogY) * q11EdgeS004G033082P07LogP6) / ((1 : Rat) - (q11EdgeS004G033082P07LogY ^ 2))))) + ((q11EdgeS004G033082P07LogUp - q11EdgeS004G033082P07LogDown) / q11EdgeS004G033082P07LogDown)) + ((q11EdgeS004G033082P07LogK : Rat) * L2.hi))) = N3.frac (373160343166) 1099511627776 := root129_rup_cert (373160343166 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G033082P07LogPositive.lo = N3.frac (186580171253) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G033082P07LogPositive.hi = N3.frac (186580171583) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (373160342506 : Int) * 549755813888 = (186580171253 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G033082P07LogY) * q11EdgeS004G033082P07LogP6) / ((1 : Rat) - (q11EdgeS004G033082P07LogY ^ 2))))) + ((q11EdgeS004G033082P07LogK : Rat) * L2.lo))) = q11EdgeS004G033082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (373160343166 : Int) * 549755813888 = (186580171583 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G033082P07LogY * q11EdgeS004G033082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G033082P07LogY) * q11EdgeS004G033082P07LogP6) / ((1 : Rat) - (q11EdgeS004G033082P07LogY ^ 2))))) + ((q11EdgeS004G033082P07LogUp - q11EdgeS004G033082P07LogDown) / q11EdgeS004G033082P07LogDown)) + ((q11EdgeS004G033082P07LogK : Rat) * L2.hi))) = q11EdgeS004G033082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G033082P07LogValue : QI := ⟨((186580171253 : Rat) / 549755813888), ((186580171583 : Rat) / 549755813888)⟩
theorem q11EdgeS004G033082P07LogValue_exact : logI q11EdgeS004G033082P07LogArgument = q11EdgeS004G033082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082P07LogArgument q11EdgeS004G033082P07LogK q11EdgeS004G033082P07LogPositive q11EdgeS004G033082P07LogValue q11EdgeS004G033082P07LogK_exact q11EdgeS004G033082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P07LogArgument = N3.frac (3686957768546169900993683838284688236249) (2625875358444181231522084603154906640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2625875358444181231522084603154906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2625875358444181231522084603154906640624 rfl
  have hInt7 : (0 : Int) * 2625875358444181231522084603154906640625 < (3686957768546169900993683838284688236249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3686957768546169900993683838284688236248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P07LogPositive.lo = N3.frac (186580171253) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G033082P07LogPositive.hi = N3.frac (186580171583) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G033082P07LogValue.lo = N3.frac (186580171253) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G033082P07LogValue.hi = N3.frac (186580171583) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (186580171253 : Int) * 549755813888 = (186580171253 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G033082P07LogPositive.lo = q11EdgeS004G033082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (186580171583 : Int) * 549755813888 = (186580171583 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G033082P07LogPositive.hi = q11EdgeS004G033082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082P07AtanMagnitude : Rat := ((34521736770521953307 : Rat) / 49952051598437500000)
def q11EdgeS004G033082P07AtanReduced : Rat := ((34521736770521953307 : Rat) / 49952051598437500000)
def q11EdgeS004G033082P07AtanRatio : Rat := ((-11769207713224686772 : Rat) / 303373416705315859921)
def q11EdgeS004G033082P07AtanDown : Rat := ((-42654959261 : Rat) / 1099511627776)
def q11EdgeS004G033082P07AtanUp : Rat := ((-10663739815 : Rat) / 274877906944)
def q11EdgeS004G033082P07AtanIndex : Nat := 3
theorem q11EdgeS004G033082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082P07AtanArgument = q11EdgeS004G033082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082P07AtanArgument = N3.frac (34521736770521953307) (49952051598437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49952051598437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49952051598437499999 rfl
  have hInt5 : (0 : Int) * 49952051598437500000 ≤ (34521736770521953307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34521736770521953307 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P07AtanMagnitude = N3.frac (34521736770521953307) (49952051598437500000) := rfl
  have hInt8 : (49952051598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49952051598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34521736770521953307 : Int) * 49952051598437500000 = (34521736770521953307 : Int) * 49952051598437500000 := rfl
  have hBridge11 : q11EdgeS004G033082P07AtanArgument = q11EdgeS004G033082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082P07AtanMagnitude = q11EdgeS004G033082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G033082P07AtanMagnitude = N3.frac (34521736770521953307) (49952051598437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (49952051598437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49952051598437499999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (34521736770521953307 : Int) * 1 ≤ (1 : Int) * 49952051598437500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15430314827915546693 rfl
  have hBridge6 : q11EdgeS004G033082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P07AtanReduced = N3.frac (34521736770521953307) (49952051598437500000) := rfl
  have hInt8 : (49952051598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49952051598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34521736770521953307 : Int) * 49952051598437500000 = (34521736770521953307 : Int) * 49952051598437500000 := rfl
  have hBridge11 : q11EdgeS004G033082P07AtanMagnitude = q11EdgeS004G033082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P07AtanIndex_exact : atIdx q11EdgeS004G033082P07AtanReduced = q11EdgeS004G033082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G033082P07AtanReduced = N3.frac (34521736770521953307) (49952051598437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (49952051598437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49952051598437499999 rfl
  have hInt12 : (1 : Int) * 49952051598437500000 ≤ (34521736770521953307 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226221842565738126456 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (49952051598437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49952051598437499999 rfl
  have hInt24 : (3 : Int) * 49952051598437500000 ≤ (34521736770521953307 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126317739368863126456 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (49952051598437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49952051598437499999 rfl
  have hInt36 : (5 : Int) * 49952051598437500000 ≤ (34521736770521953307 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26413636171988126456 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G033082P07AtanIndex]
theorem q11EdgeS004G033082P07AtanRatio_exact : (q11EdgeS004G033082P07AtanReduced - (q11EdgeS004G033082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082P07AtanReduced * ((q11EdgeS004G033082P07AtanIndex : Rat) / 4)) = q11EdgeS004G033082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G033082P07AtanReduced = N3.frac (34521736770521953307) (49952051598437500000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G033082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G033082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G033082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49952051598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49952051598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34521736770521953307 : Int) * 4 - (3 : Int) * 49952051598437500000) * (49952051598437500000 : Int) = (-2942301928306171693 : Int) * 49952051598437500000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082P07AtanReduced - ((q11EdgeS004G033082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2942301928306171693) (49952051598437500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49952051598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34521736770521953307 : Int) * (3 : Int) * (199808206393750000000 : Int) = (103565210311565859921 : Int) * 49952051598437500000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082P07AtanReduced * ((q11EdgeS004G033082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (103565210311565859921) (199808206393750000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 199808206393750000000 + (103565210311565859921 : Int) * 1) * (199808206393750000000 : Int) = (303373416705315859921 : Int) * 1 * 199808206393750000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082P07AtanReduced * ((q11EdgeS004G033082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (303373416705315859921) (199808206393750000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49952051598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (199808206393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (303373416705315859921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303373416705315859921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2942301928306171693 : Int) * 199808206393750000000 * (303373416705315859921 : Int) = (-11769207713224686772 : Int) * 49952051598437500000 * (303373416705315859921 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P07AtanReduced - ((q11EdgeS004G033082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P07AtanReduced * ((q11EdgeS004G033082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-11769207713224686772) (303373416705315859921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082P07AtanRatio = N3.frac (-11769207713224686772) (303373416705315859921) := rfl
  have hInt35 : (303373416705315859921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (303373416705315859921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-11769207713224686772 : Int) * 303373416705315859921 = (-11769207713224686772 : Int) * 303373416705315859921 := rfl
  have hBridge38 : ((q11EdgeS004G033082P07AtanReduced - ((q11EdgeS004G033082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P07AtanReduced * ((q11EdgeS004G033082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082P07AtanDown_exact : rdn q11EdgeS004G033082P07AtanRatio = q11EdgeS004G033082P07AtanDown := by
  have hBridge1 : q11EdgeS004G033082P07AtanRatio = N3.frac (-11769207713224686772) (303373416705315859921) := rfl
  have hInt2 : 0 < (303373416705315859921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-42654959261 : Int) * 303373416705315859921 ≤ (-11769207713224686772 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34094892357982699309 rfl
  have hInt4 : (-11769207713224686772 : Int) * 1099511627776 < ((-42654959261 : Int)+1) * 303373416705315859921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269278524347333160611 rfl
  have hBridge5 : (rdn q11EdgeS004G033082P07AtanRatio) = N3.frac (-42654959261) 1099511627776 := root129_rdn_cert (-42654959261 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-42654959261 : Int) * 1099511627776 = (-42654959261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082P07AtanRatio) = q11EdgeS004G033082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082P07AtanUp_exact : rup q11EdgeS004G033082P07AtanRatio = q11EdgeS004G033082P07AtanUp := by
  have hBridge1 : q11EdgeS004G033082P07AtanRatio = N3.frac (-11769207713224686772) (303373416705315859921) := rfl
  have hInt2 : 0 < (303373416705315859921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-42654959260 : Int)-1) * 303373416705315859921 < (-11769207713224686772 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34094892357982699308 rfl
  have hInt4 : (-11769207713224686772 : Int) * 1099511627776 ≤ (-42654959260 : Int) * 303373416705315859921 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 269278524347333160612 rfl
  have hBridge5 : (rup q11EdgeS004G033082P07AtanRatio) = N3.frac (-42654959260) 1099511627776 := root129_rup_cert (-42654959260 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P07AtanUp = N3.frac (-10663739815) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-42654959260 : Int) * 274877906944 = (-10663739815 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082P07AtanRatio) = q11EdgeS004G033082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082P07AtanH0 : Rat := ((8943011186050641118841196733774204767434810132046640042210071299385092529977093911183684693602286104267803237123488719620173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G033082P07AtanH1 : Rat := ((2464839643916611927836707893071406091237089746573317184945760672277112990824055607367283235875814427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G033082P07AtanH2 : Rat := ((1223110289055013722779243091498258025812564269001569490705503507537583829693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G033082P07AtanH3 : Rat := ((144519503397759463885420092876238909962336535439215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G033082P07AtanH4 : Rat := ((13281809005814902794772847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G033082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P07AtanP1 : Rat := ((1819445549557569666121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G033082P07AtanP2 : Rat := ((3310382107804846695873423023436283415186641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G033082P07AtanP3 : Rat := ((6023059993380535128015936787829003048518615873633654043269489561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G033082P07AtanP4 : Rat := ((10958629699674459651442678831108994837691485141126314121947493401238404970752864862881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G033082P07AtanP5 : Rat := ((19938630036322101864588636398143763863133026875033463032495641611451718185917123301232592398269791616154601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G033082P07AtanP6 : Rat := ((36277251683861131860112651650033700572408117384002360476250765465586007148454073392345420696008253508436575654820514869487972721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G033082P07AtanH6_exact : hsum (-q11EdgeS004G033082P07AtanDown ^ 2) 6 0 = q11EdgeS004G033082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge8 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (-1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082P07AtanH5_exact : hsum (-q11EdgeS004G033082P07AtanDown ^ 2) 5 1 = q11EdgeS004G033082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge8 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (-1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1819445549557569666121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH6)) = q11EdgeS004G033082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P07AtanDown ^ 2) 5 0 q11EdgeS004G033082P07AtanH6 q11EdgeS004G033082P07AtanH5 q11EdgeS004G033082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f9a81f06e437d2a9 : q11EdgeS004G033082P07AtanH4 = N3.frac (13281809005814902794772847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanH4_exact : hsum (-q11EdgeS004G033082P07AtanDown ^ 2) 4 2 = q11EdgeS004G033082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge8 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (-1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P07AtanH4 = N3.frac (13281809005814902794772847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9a81f06e437d2a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1819445549557569666121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1819445549557569666121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH5) = N3.frac (-1819445549557569666121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1819445549557569666121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281809005814902794772847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH5)) = N3.frac (13281809005814902794772847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281809005814902794772847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281809005814902794772847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH5)) = q11EdgeS004G033082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P07AtanDown ^ 2) 4 1 q11EdgeS004G033082P07AtanH5 q11EdgeS004G033082P07AtanH4 q11EdgeS004G033082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_15cf1fa96c903a1c : q11EdgeS004G033082P07AtanH3 = N3.frac (144519503397759463885420092876238909962336535439215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanH3_exact : hsum (-q11EdgeS004G033082P07AtanDown ^ 2) 3 3 = q11EdgeS004G033082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge8 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (-1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P07AtanH3 = N3.frac (144519503397759463885420092876238909962336535439215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15cf1fa96c903a1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P07AtanH4 = N3.frac (13281809005814902794772847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9a81f06e437d2a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1819445549557569666121 : Int) * (13281809005814902794772847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24165528285703573820672223239015569085826616487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH4) = N3.frac (-24165528285703573820672223239015569085826616487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24165528285703573820672223239015569085826616487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144519503397759463885420092876238909962336535439215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH4)) = N3.frac (144519503397759463885420092876238909962336535439215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144519503397759463885420092876238909962336535439215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144519503397759463885420092876238909962336535439215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH4)) = q11EdgeS004G033082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P07AtanDown ^ 2) 3 2 q11EdgeS004G033082P07AtanH4 q11EdgeS004G033082P07AtanH3 q11EdgeS004G033082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5a63e55311fd8a7a : q11EdgeS004G033082P07AtanH2 = N3.frac (1223110289055013722779243091498258025812564269001569490705503507537583829693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanH2_exact : hsum (-q11EdgeS004G033082P07AtanDown ^ 2) 2 4 = q11EdgeS004G033082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge8 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (-1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P07AtanH2 = N3.frac (1223110289055013722779243091498258025812564269001569490705503507537583829693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a63e55311fd8a7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P07AtanH3 = N3.frac (144519503397759463885420092876238909962336535439215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15cf1fa96c903a1c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1819445549557569666121 : Int) * (144519503397759463885420092876238909962336535439215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-262945367281323524396415303316901131176414306646889454553917991640335015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH3) = N3.frac (-262945367281323524396415303316901131176414306646889454553917991640335015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-262945367281323524396415303316901131176414306646889454553917991640335015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223110289055013722779243091498258025812564269001569490705503507537583829693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH3)) = N3.frac (1223110289055013722779243091498258025812564269001569490705503507537583829693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223110289055013722779243091498258025812564269001569490705503507537583829693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223110289055013722779243091498258025812564269001569490705503507537583829693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH3)) = q11EdgeS004G033082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P07AtanDown ^ 2) 2 3 q11EdgeS004G033082P07AtanH3 q11EdgeS004G033082P07AtanH2 q11EdgeS004G033082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_27abb70904263d6f : q11EdgeS004G033082P07AtanH1 = N3.frac (2464839643916611927836707893071406091237089746573317184945760672277112990824055607367283235875814427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanH1_exact : hsum (-q11EdgeS004G033082P07AtanDown ^ 2) 1 5 = q11EdgeS004G033082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge8 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (-1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P07AtanH1 = N3.frac (2464839643916611927836707893071406091237089746573317184945760672277112990824055607367283235875814427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27abb70904263d6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P07AtanH2 = N3.frac (1223110289055013722779243091498258025812564269001569490705503507537583829693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a63e55311fd8a7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1819445549557569666121 : Int) * (1223110289055013722779243091498258025812564269001569490705503507537583829693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2225382572039217329542177554426601129033976748616764343072384757550792452584227909237974535930853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH2) = N3.frac (-2225382572039217329542177554426601129033976748616764343072384757550792452584227909237974535930853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2225382572039217329542177554426601129033976748616764343072384757550792452584227909237974535930853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464839643916611927836707893071406091237089746573317184945760672277112990824055607367283235875814427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH2)) = N3.frac (2464839643916611927836707893071406091237089746573317184945760672277112990824055607367283235875814427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464839643916611927836707893071406091237089746573317184945760672277112990824055607367283235875814427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464839643916611927836707893071406091237089746573317184945760672277112990824055607367283235875814427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH2)) = q11EdgeS004G033082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P07AtanDown ^ 2) 1 4 q11EdgeS004G033082P07AtanH2 q11EdgeS004G033082P07AtanH1 q11EdgeS004G033082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9e11dd00811df33c : q11EdgeS004G033082P07AtanH0 = N3.frac (8943011186050641118841196733774204767434810132046640042210071299385092529977093911183684693602286104267803237123488719620173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanH0_exact : hsum (-q11EdgeS004G033082P07AtanDown ^ 2) 0 6 = q11EdgeS004G033082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge8 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (-1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P07AtanH0 = N3.frac (8943011186050641118841196733774204767434810132046640042210071299385092529977093911183684693602286104267803237123488719620173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e11dd00811df33c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P07AtanH1 = N3.frac (2464839643916611927836707893071406091237089746573317184945760672277112990824055607367283235875814427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27abb70904263d6f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1819445549557569666121 : Int) * (2464839643916611927836707893071406091237089746573317184945760672277112990824055607367283235875814427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4484641520497144316563197216231377117620440106619429748163371028251480311260828208036455513391481657601253762081344927667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH1) = N3.frac (-4484641520497144316563197216231377117620440106619429748163371028251480311260828208036455513391481657601253762081344927667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4484641520497144316563197216231377117620440106619429748163371028251480311260828208036455513391481657601253762081344927667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943011186050641118841196733774204767434810132046640042210071299385092529977093911183684693602286104267803237123488719620173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH1)) = N3.frac (8943011186050641118841196733774204767434810132046640042210071299385092529977093911183684693602286104267803237123488719620173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943011186050641118841196733774204767434810132046640042210071299385092529977093911183684693602286104267803237123488719620173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943011186050641118841196733774204767434810132046640042210071299385092529977093911183684693602286104267803237123488719620173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P07AtanDown ^ 2)) * q11EdgeS004G033082P07AtanH1)) = q11EdgeS004G033082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P07AtanDown ^ 2) 0 5 q11EdgeS004G033082P07AtanH1 q11EdgeS004G033082P07AtanH0 q11EdgeS004G033082P07AtanH1_exact hBridge33
theorem q11EdgeS004G033082P07AtanP0_exact : (q11EdgeS004G033082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G033082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bfc9c8dc136c0ff4 : q11EdgeS004G033082P07AtanP1 = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanP1_exact : (q11EdgeS004G033082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G033082P07AtanP1 = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bfc9c8dc136c0ff4
  have hBridge2 : q11EdgeS004G033082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge10 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1819445549557569666121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P07AtanP0 * (q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1819445549557569666121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1819445549557569666121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P07AtanP0 * (q11EdgeS004G033082P07AtanDown ^ 2)) = q11EdgeS004G033082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P07AtanDown ^ 2) 0 q11EdgeS004G033082P07AtanP0 q11EdgeS004G033082P07AtanP1 q11EdgeS004G033082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0f3d1f3d1d246598 : q11EdgeS004G033082P07AtanP2 = N3.frac (3310382107804846695873423023436283415186641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanP2_exact : (q11EdgeS004G033082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G033082P07AtanP2 = N3.frac (3310382107804846695873423023436283415186641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f3d1f3d1d246598
  have hBridge2 : q11EdgeS004G033082P07AtanP1 = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bfc9c8dc136c0ff4
  have hBridge3 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge10 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1819445549557569666121 : Int) * (1819445549557569666121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3310382107804846695873423023436283415186641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P07AtanP1 * (q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (3310382107804846695873423023436283415186641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3310382107804846695873423023436283415186641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3310382107804846695873423023436283415186641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P07AtanP1 * (q11EdgeS004G033082P07AtanDown ^ 2)) = q11EdgeS004G033082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P07AtanDown ^ 2) 1 q11EdgeS004G033082P07AtanP1 q11EdgeS004G033082P07AtanP2 q11EdgeS004G033082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fe7bf725a4527ec5 : q11EdgeS004G033082P07AtanP3 = N3.frac (6023059993380535128015936787829003048518615873633654043269489561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanP3_exact : (q11EdgeS004G033082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G033082P07AtanP3 = N3.frac (6023059993380535128015936787829003048518615873633654043269489561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fe7bf725a4527ec5
  have hBridge2 : q11EdgeS004G033082P07AtanP2 = N3.frac (3310382107804846695873423023436283415186641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f3d1f3d1d246598
  have hBridge3 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge10 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3310382107804846695873423023436283415186641 : Int) * (1819445549557569666121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6023059993380535128015936787829003048518615873633654043269489561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P07AtanP2 * (q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (6023059993380535128015936787829003048518615873633654043269489561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6023059993380535128015936787829003048518615873633654043269489561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6023059993380535128015936787829003048518615873633654043269489561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P07AtanP2 * (q11EdgeS004G033082P07AtanDown ^ 2)) = q11EdgeS004G033082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P07AtanDown ^ 2) 2 q11EdgeS004G033082P07AtanP2 q11EdgeS004G033082P07AtanP3 q11EdgeS004G033082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bb023567a8d29c44 : q11EdgeS004G033082P07AtanP4 = N3.frac (10958629699674459651442678831108994837691485141126314121947493401238404970752864862881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanP4_exact : (q11EdgeS004G033082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G033082P07AtanP4 = N3.frac (10958629699674459651442678831108994837691485141126314121947493401238404970752864862881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb023567a8d29c44
  have hBridge2 : q11EdgeS004G033082P07AtanP3 = N3.frac (6023059993380535128015936787829003048518615873633654043269489561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fe7bf725a4527ec5
  have hBridge3 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge10 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6023059993380535128015936787829003048518615873633654043269489561 : Int) * (1819445549557569666121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10958629699674459651442678831108994837691485141126314121947493401238404970752864862881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P07AtanP3 * (q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (10958629699674459651442678831108994837691485141126314121947493401238404970752864862881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10958629699674459651442678831108994837691485141126314121947493401238404970752864862881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10958629699674459651442678831108994837691485141126314121947493401238404970752864862881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P07AtanP3 * (q11EdgeS004G033082P07AtanDown ^ 2)) = q11EdgeS004G033082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P07AtanDown ^ 2) 3 q11EdgeS004G033082P07AtanP3 q11EdgeS004G033082P07AtanP4 q11EdgeS004G033082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_276eeebbc17f4121 : q11EdgeS004G033082P07AtanP5 = N3.frac (19938630036322101864588636398143763863133026875033463032495641611451718185917123301232592398269791616154601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanP5_exact : (q11EdgeS004G033082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G033082P07AtanP5 = N3.frac (19938630036322101864588636398143763863133026875033463032495641611451718185917123301232592398269791616154601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_276eeebbc17f4121
  have hBridge2 : q11EdgeS004G033082P07AtanP4 = N3.frac (10958629699674459651442678831108994837691485141126314121947493401238404970752864862881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb023567a8d29c44
  have hBridge3 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge10 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10958629699674459651442678831108994837691485141126314121947493401238404970752864862881 : Int) * (1819445549557569666121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (19938630036322101864588636398143763863133026875033463032495641611451718185917123301232592398269791616154601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P07AtanP4 * (q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (19938630036322101864588636398143763863133026875033463032495641611451718185917123301232592398269791616154601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19938630036322101864588636398143763863133026875033463032495641611451718185917123301232592398269791616154601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (19938630036322101864588636398143763863133026875033463032495641611451718185917123301232592398269791616154601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P07AtanP4 * (q11EdgeS004G033082P07AtanDown ^ 2)) = q11EdgeS004G033082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P07AtanDown ^ 2) 4 q11EdgeS004G033082P07AtanP4 q11EdgeS004G033082P07AtanP5 q11EdgeS004G033082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2826c88712ef7f7c : q11EdgeS004G033082P07AtanP6 = N3.frac (36277251683861131860112651650033700572408117384002360476250765465586007148454073392345420696008253508436575654820514869487972721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanP6_exact : (q11EdgeS004G033082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G033082P07AtanP6 = N3.frac (36277251683861131860112651650033700572408117384002360476250765465586007148454073392345420696008253508436575654820514869487972721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2826c88712ef7f7c
  have hBridge2 : q11EdgeS004G033082P07AtanP5 = N3.frac (19938630036322101864588636398143763863133026875033463032495641611451718185917123301232592398269791616154601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_276eeebbc17f4121
  have hBridge3 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42654959261 : Int) * (-42654959261 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1819445549557569666121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P07AtanDown ^ 2) = (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanDown) := pow_two q11EdgeS004G033082P07AtanDown
  have hBridge10 : (q11EdgeS004G033082P07AtanDown ^ 2) = N3.frac (1819445549557569666121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19938630036322101864588636398143763863133026875033463032495641611451718185917123301232592398269791616154601 : Int) * (1819445549557569666121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (36277251683861131860112651650033700572408117384002360476250765465586007148454073392345420696008253508436575654820514869487972721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P07AtanP5 * (q11EdgeS004G033082P07AtanDown ^ 2)) = N3.frac (36277251683861131860112651650033700572408117384002360476250765465586007148454073392345420696008253508436575654820514869487972721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36277251683861131860112651650033700572408117384002360476250765465586007148454073392345420696008253508436575654820514869487972721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (36277251683861131860112651650033700572408117384002360476250765465586007148454073392345420696008253508436575654820514869487972721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P07AtanP5 * (q11EdgeS004G033082P07AtanDown ^ 2)) = q11EdgeS004G033082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P07AtanDown ^ 2) 5 q11EdgeS004G033082P07AtanP5 q11EdgeS004G033082P07AtanP6 q11EdgeS004G033082P07AtanP5_exact hBridge19
def q11EdgeS004G033082P07AtanSeries : QI := ⟨((-5995098333175259143895535887450563905420916548324895124837970316534555995826454622760175846581095065135309151398638109187417112505082502627467031562102992882229 : Rat) / (45045 * 2 ^ 520)), ((-5995098333034639969723037497142328059630915024552547066053162141219442076430900947229406255628660348540428091592745156330744742470872770589367826928402319979979 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G033082P07AtanShifted : QI := ⟨((8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G033082P07AtanPositive : QI := ⟨((8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G033082P07AtanValue : QI := ⟨((166225842939 : Rat) / 274877906944), ((332451685879 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_da76d21c04db4ad0 : q11EdgeS004G033082P07AtanSeries.lo = N3.frac (-5995098333175259143895535887450563905420916548324895124837970316534555995826454622760175846581095065135309151398638109187417112505082502627467031562102992882229) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_181b15682bafa92e : q11EdgeS004G033082P07AtanSeries.hi = N3.frac (-5995098333034639969723037497142328059630915024552547066053162141219442076430900947229406255628660348540428091592745156330744742470872770589367826928402319979979) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanSeries_exact : atser q11EdgeS004G033082P07AtanRatio = q11EdgeS004G033082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082P07AtanRatio q11EdgeS004G033082P07AtanDown q11EdgeS004G033082P07AtanUp q11EdgeS004G033082P07AtanH0 q11EdgeS004G033082P07AtanP6 q11EdgeS004G033082P07AtanSeries
    q11EdgeS004G033082P07AtanDown_exact q11EdgeS004G033082P07AtanUp_exact q11EdgeS004G033082P07AtanH0_exact q11EdgeS004G033082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P07AtanDown = N3.frac (-42654959261) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082P07AtanUp = N3.frac (-10663739815) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G033082P07AtanH0 = N3.frac (8943011186050641118841196733774204767434810132046640042210071299385092529977093911183684693602286104267803237123488719620173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e11dd00811df33c
  have hBridge7 : q11EdgeS004G033082P07AtanP6 = N3.frac (36277251683861131860112651650033700572408117384002360476250765465586007148454073392345420696008253508436575654820514869487972721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2826c88712ef7f7c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-42654959261 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42654959260 rfl
  have hBridge11 : q11EdgeS004G033082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-42654959261 : Int) * (8943011186050641118841196733774204767434810132046640042210071299385092529977093911183684693602286104267803237123488719620173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-381463777811657388407102706207624967127603805655719461552401911679176456216888362044711222893474781114009545313466334161591530708772153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanH0) = N3.frac (-381463777811657388407102706207624967127603805655719461552401911679176456216888362044711222893474781114009545313466334161591530708772153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G033082P07AtanDown) = N3.frac (42654959261) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42654959261) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42654959261 : Int) * (36277251683861131860112651650033700572408117384002360476250765465586007148454073392345420696008253508436575654820514869487972721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1547404692676140230674454307002871927193140627680326579242312958954636832408963279679997989028138318722122454358713460025054208343734319181 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G033082P07AtanDown) * q11EdgeS004G033082P07AtanP6) = N3.frac (1547404692676140230674454307002871927193140627680326579242312958954636832408963279679997989028138318722122454358713460025054208343734319181) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1547404692676140230674454307002871927193140627680326579242312958954636832408963279679997989028138318722122454358713460025054208343734319181 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1547404692676140230674454307002871927193140627680326579242312958954636832408963279679997989028138318722122454358713460025054208343734319181 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G033082P07AtanDown) * q11EdgeS004G033082P07AtanP6) / (13 : Rat)) = N3.frac (1547404692676140230674454307002871927193140627680326579242312958954636832408963279679997989028138318722122454358713460025054208343734319181) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-381463777811657388407102706207624967127603805655719461552401911679176456216888362044711222893474781114009545313466334161591530708772153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1547404692676140230674454307002871927193140627680326579242312958954636832408963279679997989028138318722122454358713460025054208343734319181 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5995098333175259143895535887450563905420916548324895124837970316534555995826454622760175846581095065135309151398638109187417112505082502627467031562102992882229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanH0) - (((-q11EdgeS004G033082P07AtanDown) * q11EdgeS004G033082P07AtanP6) / (13 : Rat))) = N3.frac (-5995098333175259143895535887450563905420916548324895124837970316534555995826454622760175846581095065135309151398638109187417112505082502627467031562102992882229) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-381463777811657388407102706207624967127603805655719461552401911679176456216888362044711222893474781114009545313466334161591530708772153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1547404692676140230674454307002871927193140627680326579242312958954636832408963279679997989028138318722122454358713460025054208343734319181 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5995098333175259133172021367204912106846948200794992669389505766709892801677225817204542597986979536952923087433639560443108503799198224653841367740024160957899 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanH0) + (((-q11EdgeS004G033082P07AtanDown) * q11EdgeS004G033082P07AtanP6) / (13 : Rat))) = N3.frac (-5995098333175259133172021367204912106846948200794992669389505766709892801677225817204542597986979536952923087433639560443108503799198224653841367740024160957899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-10663739815 : Int) * 1099511627776 - (-42654959261 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G033082P07AtanUp - q11EdgeS004G033082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-5995098333175259133172021367204912106846948200794992669389505766709892801677225817204542597986979536952923087433639560443108503799198224653841367740024160957899 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-5995098333034639969723037497142328059630915024552547066053162141219442076430900947229406255628660348540428091592745156330744742470872770589367826928402319979979 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanH0) + (((-q11EdgeS004G033082P07AtanDown) * q11EdgeS004G033082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P07AtanUp - q11EdgeS004G033082P07AtanDown)) = N3.frac (-5995098333034639969723037497142328059630915024552547066053162141219442076430900947229406255628660348540428091592745156330744742470872770589367826928402319979979) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G033082P07AtanSeries.lo = N3.frac (-5995098333175259143895535887450563905420916548324895124837970316534555995826454622760175846581095065135309151398638109187417112505082502627467031562102992882229) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da76d21c04db4ad0
  have hBridge53 : q11EdgeS004G033082P07AtanSeries.hi = N3.frac (-5995098333034639969723037497142328059630915024552547066053162141219442076430900947229406255628660348540428091592745156330744742470872770589367826928402319979979) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_181b15682bafa92e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-5995098333175259143895535887450563905420916548324895124837970316534555995826454622760175846581095065135309151398638109187417112505082502627467031562102992882229 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5995098333175259143895535887450563905420916548324895124837970316534555995826454622760175846581095065135309151398638109187417112505082502627467031562102992882229 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanH0) - (((-q11EdgeS004G033082P07AtanDown) * q11EdgeS004G033082P07AtanP6) / (13 : Rat))) = q11EdgeS004G033082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-5995098333034639969723037497142328059630915024552547066053162141219442076430900947229406255628660348540428091592745156330744742470872770589367826928402319979979 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-5995098333034639969723037497142328059630915024552547066053162141219442076430900947229406255628660348540428091592745156330744742470872770589367826928402319979979 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G033082P07AtanDown * q11EdgeS004G033082P07AtanH0) + (((-q11EdgeS004G033082P07AtanDown) * q11EdgeS004G033082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P07AtanUp - q11EdgeS004G033082P07AtanDown)) = q11EdgeS004G033082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a70bcebda85c056b : q11EdgeS004G033082P07AtanShifted.lo = N3.frac (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3eadc69eaa2de8ad : q11EdgeS004G033082P07AtanShifted.hi = N3.frac (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanShifted_exact : atanS q11EdgeS004G033082P07AtanReduced = q11EdgeS004G033082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082P07AtanReduced q11EdgeS004G033082P07AtanRatio q11EdgeS004G033082P07AtanIndex q11EdgeS004G033082P07AtanSeries q11EdgeS004G033082P07AtanShifted
    q11EdgeS004G033082P07AtanIndex_exact q11EdgeS004G033082P07AtanRatio_exact q11EdgeS004G033082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082P07AtanSeries.lo = N3.frac (-5995098333175259143895535887450563905420916548324895124837970316534555995826454622760175846581095065135309151398638109187417112505082502627467031562102992882229) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da76d21c04db4ad0
  have hBridge9 : q11EdgeS004G033082P07AtanSeries.hi = N3.frac (-5995098333034639969723037497142328059630915024552547066053162141219442076430900947229406255628660348540428091592745156330744742470872770589367826928402319979979) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_181b15682bafa92e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5995098333175259143895535887450563905420916548324895124837970316534555995826454622760175846581095065135309151398638109187417112505082502627467031562102992882229 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G033082P07AtanSeries.lo) = N3.frac (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-5995098333034639969723037497142328059630915024552547066053162141219442076430900947229406255628660348540428091592745156330744742470872770589367826928402319979979 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G033082P07AtanSeries.hi) = N3.frac (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082P07AtanShifted.lo = N3.frac (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a70bcebda85c056b
  have hBridge21 : q11EdgeS004G033082P07AtanShifted.hi = N3.frac (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3eadc69eaa2de8ad
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G033082P07AtanSeries.lo) = q11EdgeS004G033082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G033082P07AtanSeries.hi) = q11EdgeS004G033082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2292a2dc606eee2b : q11EdgeS004G033082P07AtanPositive.lo = N3.frac (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_246d9d643568d7ba : q11EdgeS004G033082P07AtanPositive.hi = N3.frac (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P07AtanPositive_exact : atanP q11EdgeS004G033082P07AtanMagnitude = q11EdgeS004G033082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082P07AtanMagnitude q11EdgeS004G033082P07AtanReduced q11EdgeS004G033082P07AtanShifted q11EdgeS004G033082P07AtanPositive
    q11EdgeS004G033082P07AtanReduced_exact q11EdgeS004G033082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P07AtanMagnitude = N3.frac (34521736770521953307) (49952051598437500000) := rfl
  have hInt5 : 0 < (49952051598437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49952051598437499999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (34521736770521953307 : Int) * 1 ≤ (1 : Int) * 49952051598437500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15430314827915546693 rfl
  have hBridge8 : q11EdgeS004G033082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P07AtanShifted.lo = N3.frac (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a70bcebda85c056b
  have hBridge10 : q11EdgeS004G033082P07AtanShifted.hi = N3.frac (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3eadc69eaa2de8ad
  have hBridge11 : q11EdgeS004G033082P07AtanPositive.lo = N3.frac (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2292a2dc606eee2b
  have hBridge12 : q11EdgeS004G033082P07AtanPositive.hi = N3.frac (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_246d9d643568d7ba
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G033082P07AtanShifted.lo = q11EdgeS004G033082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G033082P07AtanShifted.hi = q11EdgeS004G033082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G033082P07AtanValue_exact : atanI q11EdgeS004G033082P07AtanArgument = q11EdgeS004G033082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082P07AtanArgument q11EdgeS004G033082P07AtanMagnitude q11EdgeS004G033082P07AtanPositive q11EdgeS004G033082P07AtanValue
    q11EdgeS004G033082P07AtanMagnitude_exact q11EdgeS004G033082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P07AtanArgument = N3.frac (34521736770521953307) (49952051598437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49952051598437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49952051598437499999 rfl
  have hInt7 : (0 : Int) * 49952051598437500000 ≤ (34521736770521953307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34521736770521953307 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P07AtanPositive.lo = N3.frac (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2292a2dc606eee2b
  have hBridge10 : q11EdgeS004G033082P07AtanPositive.hi = N3.frac (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_246d9d643568d7ba
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (664903371756 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2270470017645700935316810947501662499880435003087425716450876244689945043851512374899610361194299298361833884863374262013734985928678518372711644302851192951779390051355459584 rfl
  have hInt13 : (8916678992343816965683928607389653938870105774417990519378402638410603843145568554336678772428416602984399827520379453067413112542456521185681697513515615102087660802637200859 : Int) * 1099511627776 < ((664903371756 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12474517975622470118157602041858257881279429093313559627776609722899089642053344157572079769687735977524335183789220077847284146182262234636006708223492999048220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G033082P07AtanPositive.lo) = N3.frac (664903371756) 1099511627776 := root129_rdn_cert (664903371756 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((664903371758 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2270471158299982843443131466747462464129138942143182631658266370554002226745899208389712458613359255622046802500043623810822149641922232720304229050787686257545094519718936575 rfl
  have hInt17 : (8916678992357227455178930476172510641969898386924824429130367115173622595766135921775021437843275270837641882394102536856394409673758816838380241501593188021219769352917451301 : Int) * 1099511627776 ≤ (664903371758 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12474516834968188210031281522612457917030725154257802712569219597035032459158957324081977672268676020264122266152550716050196982469018520288414123475556505742454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G033082P07AtanPositive.hi) = N3.frac (664903371758) 1099511627776 := root129_rup_cert (664903371758 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082P07AtanValue.lo = N3.frac (166225842939) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G033082P07AtanValue.hi = N3.frac (332451685879) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (664903371756 : Int) * 274877906944 = (166225842939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082P07AtanPositive.lo) = q11EdgeS004G033082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (664903371758 : Int) * 549755813888 = (332451685879 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082P07AtanPositive.hi) = q11EdgeS004G033082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082P07 : EV := ⟨⟨((2070158737 : Rat) / 68719476736), ((16561270009 : Rat) / 549755813888)⟩, ⟨((186580171253 : Rat) / 1099511627776), ((186580171583 : Rat) / 1099511627776)⟩, ⟨((166225842939 : Rat) / 274877906944), ((332451685879 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G033082P07AtU_exact : edge q11EdgeS004G033082P07U q11EdgeS004G033082Y = q11EdgeS004G033082P07 := by
  refine q11Edge082_exact q11EdgeS004G033082P07U q11EdgeS004G033082Y q11EdgeS004G033082P07LogArgument q11EdgeS004G033082P07AtanArgument q11EdgeS004G033082P07LogValue q11EdgeS004G033082P07AtanValue q11EdgeS004G033082P07
    q11EdgeS004G033082P07LogArgument_exact q11EdgeS004G033082P07AtanArgument_exact q11EdgeS004G033082P07LogValue_exact q11EdgeS004G033082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P07U = N3.frac (34521736770521953307) (51243295741435105625) := rfl
  have hBridge5 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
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
  have hInt17 : 0 < (51243295741435105625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51243295741435105624 rfl
  have hInt18 : (0 : Int) * 51243295741435105625 ≤ (34521736770521953307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34521736770521953307 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082P07LogValue.lo = N3.frac (186580171253) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G033082P07LogValue.hi = N3.frac (186580171583) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (186580171253 : Int) * (1099511627776 : Int) = (186580171253 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.lo) = N3.frac (186580171253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (186580171583 : Int) * (1099511627776 : Int) = (186580171583 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.hi) = N3.frac (186580171583) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082P07AtanValue.lo = N3.frac (166225842939) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G033082P07AtanValue.hi = N3.frac (332451685879) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((186580171253 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-912931456523 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.lo) - (1 : Rat)) = N3.frac (-912931456523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (51243295741435105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (56342599513272281796014243840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34521736770521953307 : Int) * (-912931456523 : Int) * (56342599513272281796014243840000 : Int) = (-31515979431616213043506506571561 : Int) * 51243295741435105625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.lo) - (1 : Rat))) = N3.frac (-31515979431616213043506506571561) (56342599513272281796014243840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (704282493915903522450178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (166225842939 : Int) * (704282493915903522450178048 : Int) = (415166094174134788640390625 : Int) * 81989273186296169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082P07AtanValue.lo) = N3.frac (415166094174134788640390625) (704282493915903522450178048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (56342599513272281796014243840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (704282493915903522450178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (56342599513272281796014243840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-31515979431616213043506506571561 : Int) * 704282493915903522450178048 + (415166094174134788640390625 : Int) * 56342599513272281796014243840000) * (56342599513272281796014243840000 : Int) = (1697308102314570047724743428439 : Int) * 56342599513272281796014243840000 * 704282493915903522450178048 := rfl
  have hBridge57 : ((q11EdgeS004G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P07AtanValue.lo)) = N3.frac (1697308102314570047724743428439) (56342599513272281796014243840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((186580171583 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-912931456193 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.hi) - (1 : Rat)) = N3.frac (-912931456193) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (51243295741435105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (56342599513272281796014243840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34521736770521953307 : Int) * (-912931456193 : Int) * (56342599513272281796014243840000 : Int) = (-31515979420224039909234261980251 : Int) * 51243295741435105625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.hi) - (1 : Rat))) = N3.frac (-31515979420224039909234261980251) (56342599513272281796014243840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (332451685879 : Int) * (1408564987831807044900356096 : Int) = (830332188350767179860703125 : Int) * 81989273186296169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082P07AtanValue.hi) = N3.frac (830332188350767179860703125) (1408564987831807044900356096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (56342599513272281796014243840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56342599513272281796014243840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-31515979420224039909234261980251 : Int) * 1408564987831807044900356096 + (830332188350767179860703125 : Int) * 56342599513272281796014243840000) * (56342599513272281796014243840000 : Int) = (1697308113806647285193863019749 : Int) * 56342599513272281796014243840000 * 1408564987831807044900356096 := rfl
  have hBridge77 : ((q11EdgeS004G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P07AtanValue.hi)) = N3.frac (1697308113806647285193863019749) (56342599513272281796014243840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (56342599513272281796014243840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (33122539792 : Int) * 56342599513272281796014243840000 ≤ (1697308102314570047724743428439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50205480456287633605732979441664 rfl
  have hInt80 : (1697308102314570047724743428439 : Int) * 1099511627776 < ((33122539792 : Int)+1) * 56342599513272281796014243840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6137119056984648190281264398335 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P07AtanValue.lo))) = N3.frac (33122539792) 1099511627776 := root129_rdn_cert (33122539792 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (56342599513272281796014243840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((33122540018 : Int)-1) * 56342599513272281796014243840000 < (1697308113806647285193863019749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8793139867213209877398079668223 rfl
  have hInt84 : (1697308113806647285193863019749 : Int) * 1099511627776 ≤ (33122540018 : Int) * 56342599513272281796014243840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47549459646059071918616164171776 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P07AtanValue.hi))) = N3.frac (33122540018) 1099511627776 := root129_rup_cert (33122540018 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082P07.g.lo = N3.frac (2070158737) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (33122539792 : Int) * 68719476736 = (2070158737 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P07AtanValue.lo))) = q11EdgeS004G033082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082P07.g.hi = N3.frac (16561270009) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33122540018 : Int) * 549755813888 = (16561270009 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P07AtanValue.hi))) = q11EdgeS004G033082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082P07.l.lo = N3.frac (186580171253) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (186580171253 : Int) * 1099511627776 = (186580171253 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.lo) = q11EdgeS004G033082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082P07.l.hi = N3.frac (186580171583) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (186580171583 : Int) * 1099511627776 = (186580171583 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P07LogValue.hi) = q11EdgeS004G033082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082P07.a.lo = N3.frac (166225842939) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (166225842939 : Int) * 274877906944 = (166225842939 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G033082P07AtanValue.lo = q11EdgeS004G033082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082P07.a.hi = N3.frac (332451685879) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (332451685879 : Int) * 549755813888 = (332451685879 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G033082P07AtanValue.hi = q11EdgeS004G033082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082P07_exact : edge (q11EdgeS004G033082X - pinnedEdge 7) q11EdgeS004G033082Y = q11EdgeS004G033082P07 := by
  rw [q11EdgeS004G033082P07U_exact]
  exact q11EdgeS004G033082P07AtU_exact

end Li2Lean.P0.Q11Data
end
