/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G020.Coordinates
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
def q11EdgeS002G020082P00U : Rat := ((2692515842339165986911 : Rat) / 1257456665819175445000)
def q11EdgeS002G020082P00LogArgument : Rat := ((7298520937775310988671522854801312623321921 : Rat) / 1581197266413077471910230259690948025000000)
def q11EdgeS002G020082P00AtanArgument : Rat := ((2692515842339165986911 : Rat) / 221086807675000000000)
theorem q11EdgeS002G020082P00U_exact : q11EdgeS002G020082X - pinnedEdge 0 = q11EdgeS002G020082P00U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 32 - (8 : Int) * 1257456665819175445000) * (1257456665819175445000 : Int) = (2692515842339165986911 : Int) * 1257456665819175445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G020082X - pinnedEdge 0) = N3.frac (2692515842339165986911) (1257456665819175445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082P00U = N3.frac (2692515842339165986911) (1257456665819175445000) := rfl
  have hInt9 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2692515842339165986911 : Int) * 1257456665819175445000 = (2692515842339165986911 : Int) * 1257456665819175445000 := rfl
  have hBridge12 : (q11EdgeS002G020082X - pinnedEdge 0) = q11EdgeS002G020082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082P00LogArgument_exact : q11EdgeS002G020082P00U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082P00LogArgument := by
  have hBridge1 : q11EdgeS002G020082P00U = N3.frac (2692515842339165986911) (1257456665819175445000) := rfl
  have hInt2 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2692515842339165986911 : Int) * (2692515842339165986911 : Int) * (1581197266413077471910230259690948025000000 : Int) = (7249641561247388549765897854801312623321921 : Int) * 1257456665819175445000 * 1257456665819175445000 := rfl
  have hBridge6 : (q11EdgeS002G020082P00U * q11EdgeS002G020082P00U) = N3.frac (7249641561247388549765897854801312623321921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00U ^ 2) = (q11EdgeS002G020082P00U * q11EdgeS002G020082P00U) := pow_two q11EdgeS002G020082P00U
  have hBridge8 : (q11EdgeS002G020082P00U ^ 2) = N3.frac (7249641561247388549765897854801312623321921) (1581197266413077471910230259690948025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt10 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44217361535000000 : Int) * (44217361535000000 : Int) * (63247890656523098876409210387637921 : Int) = (1955175061116897556225000000000000 : Int) * 251491333163835089 * 251491333163835089 := rfl
  have hBridge14 : (q11EdgeS002G020082Y * q11EdgeS002G020082Y) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G020082Y ^ 2) = (q11EdgeS002G020082Y * q11EdgeS002G020082Y) := pow_two q11EdgeS002G020082Y
  have hBridge16 : (q11EdgeS002G020082Y ^ 2) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := hBridge15.trans hBridge14
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7249641561247388549765897854801312623321921 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 1581197266413077471910230259690948025000000) * (1581197266413077471910230259690948025000000 : Int) = (7298520937775310988671522854801312623321921 : Int) * 1581197266413077471910230259690948025000000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082P00U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (7298520937775310988671522854801312623321921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082P00LogArgument = N3.frac (7298520937775310988671522854801312623321921) (1581197266413077471910230259690948025000000) := rfl
  have hInt23 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7298520937775310988671522854801312623321921 : Int) * 1581197266413077471910230259690948025000000 = (7298520937775310988671522854801312623321921 : Int) * 1581197266413077471910230259690948025000000 := rfl
  have hBridge26 : ((q11EdgeS002G020082P00U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082P00AtanArgument_exact : q11EdgeS002G020082P00U / q11EdgeS002G020082Y = q11EdgeS002G020082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G020082P00U = N3.frac (2692515842339165986911) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2692515842339165986911 : Int) * 251491333163835089 * (221086807675000000000 : Int) = (2692515842339165986911 : Int) * 1257456665819175445000 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082P00U / q11EdgeS002G020082Y) = N3.frac (2692515842339165986911) (221086807675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082P00AtanArgument = N3.frac (2692515842339165986911) (221086807675000000000) := rfl
  have hInt10 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2692515842339165986911 : Int) * 221086807675000000000 = (2692515842339165986911 : Int) * 221086807675000000000 := rfl
  have hBridge13 : (q11EdgeS002G020082P00U / q11EdgeS002G020082Y) = q11EdgeS002G020082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082P00LogK : Int := 2
def q11EdgeS002G020082P00LogDown : Rat := ((1268786761637 : Rat) / 1099511627776)
def q11EdgeS002G020082P00LogUp : Rat := ((634393380819 : Rat) / 549755813888)
def q11EdgeS002G020082P00LogY : Rat := ((169275133861 : Rat) / 2368298389413)
theorem q11EdgeS002G020082P00LogK_exact : logRed q11EdgeS002G020082P00LogArgument = q11EdgeS002G020082P00LogK := by
  have hBridge1 : q11EdgeS002G020082P00LogArgument = N3.frac (7298520937775310988671522854801312623321921) (1581197266413077471910230259690948025000000) := rfl
  have hInt2 : (1581197266413077471910230259690948025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (760392287340143810637017045775902183036481 : Int) * 7298520937775310988671522854801312623321921 + (-3509833433158154105489166313175678834265638 : Int) * 1581197266413077471910230259690948025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082P00LogArgument.num = (7298520937775310988671522854801312623321921 : Int) ∧ q11EdgeS002G020082P00LogArgument.den = (1581197266413077471910230259690948025000000 : Nat) := N3.canonical hInt2 (760392287340143810637017045775902183036481) (-3509833433158154105489166313175678834265638) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7298520937775310988671522854801312623321921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7298520937775310988671522854801312623321921 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7298520937775310988671522854801312623321921 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581197266413077471910230259690948025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581197266413077471910230259690948025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581197266413077471910230259690948025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6324789065652309887640921038763792100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7298520937775310988671522854801312623321921 : Int) * 1 * (6324789065652309887640921038763792100000000 : Int) = (7298520937775310988671522854801312623321921 : Int) * 1581197266413077471910230259690948025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082P00LogArgument / pow2z (2 : Int)) = N3.frac (7298520937775310988671522854801312623321921) (6324789065652309887640921038763792100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6324789065652309887640921038763792100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6324789065652309887640921038763792099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7298520937775310988671522854801312623321921 : Int) * 3 ≤ (4 : Int) * 6324789065652309887640921038763792100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3403593449283306584549115590651230530034237 rfl
  have hBridge42 : (q11EdgeS002G020082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6324789065652309887640921038763792100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6324789065652309887640921038763792099999999 rfl
  have hInt45 : (2 : Int) * 6324789065652309887640921038763792100000000 ≤ (7298520937775310988671522854801312623321921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9245984682021313190732726486876353669965763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G020082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G020082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7298520937775310988671522854801312623321921 : Int) - (Nat.log2 1581197266413077471910230259690948025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G020082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G020082P00LogDown_exact : rdn (q11EdgeS002G020082P00LogArgument / pow2z q11EdgeS002G020082P00LogK) = q11EdgeS002G020082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G020082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P00LogArgument = N3.frac (7298520937775310988671522854801312623321921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6324789065652309887640921038763792100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7298520937775310988671522854801312623321921 : Int) * 1 * (6324789065652309887640921038763792100000000 : Int) = (7298520937775310988671522854801312623321921 : Int) * 1581197266413077471910230259690948025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P00LogArgument / pow2z q11EdgeS002G020082P00LogK) = N3.frac (7298520937775310988671522854801312623321921) (6324789065652309887640921038763792100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6324789065652309887640921038763792100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1268786761637 : Int) * 6324789065652309887640921038763792100000000 ≤ (7298520937775310988671522854801312623321921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4448943970126455602243815201218431473277696 rfl
  have hInt18 : (7298520937775310988671522854801312623321921 : Int) * 1099511627776 < ((1268786761637 : Int)+1) * 6324789065652309887640921038763792100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1875845095525854285397105837545360626722303 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082P00LogArgument / pow2z q11EdgeS002G020082P00LogK)) = N3.frac (1268786761637) 1099511627776 := root129_rdn_cert (1268786761637 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P00LogDown = N3.frac (1268786761637) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268786761637 : Int) * 1099511627776 = (1268786761637 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082P00LogArgument / pow2z q11EdgeS002G020082P00LogK)) = q11EdgeS002G020082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P00LogUp_exact : rup (q11EdgeS002G020082P00LogArgument / pow2z q11EdgeS002G020082P00LogK) = q11EdgeS002G020082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G020082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P00LogArgument = N3.frac (7298520937775310988671522854801312623321921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6324789065652309887640921038763792100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7298520937775310988671522854801312623321921 : Int) * 1 * (6324789065652309887640921038763792100000000 : Int) = (7298520937775310988671522854801312623321921 : Int) * 1581197266413077471910230259690948025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P00LogArgument / pow2z q11EdgeS002G020082P00LogK) = N3.frac (7298520937775310988671522854801312623321921) (6324789065652309887640921038763792100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6324789065652309887640921038763792100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1268786761638 : Int)-1) * 6324789065652309887640921038763792100000000 < (7298520937775310988671522854801312623321921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4448943970126455602243815201218431473277695 rfl
  have hInt18 : (7298520937775310988671522854801312623321921 : Int) * 1099511627776 ≤ (1268786761638 : Int) * 6324789065652309887640921038763792100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1875845095525854285397105837545360626722304 rfl
  have hBridge19 : (rup (q11EdgeS002G020082P00LogArgument / pow2z q11EdgeS002G020082P00LogK)) = N3.frac (1268786761638) 1099511627776 := root129_rup_cert (1268786761638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P00LogUp = N3.frac (634393380819) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268786761638 : Int) * 549755813888 = (634393380819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082P00LogArgument / pow2z q11EdgeS002G020082P00LogK)) = q11EdgeS002G020082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P00LogY_exact : logCoordinate q11EdgeS002G020082P00LogDown = q11EdgeS002G020082P00LogY := by
  have hBridge1 : q11EdgeS002G020082P00LogDown = N3.frac (1268786761637) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1268786761637 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (169275133861 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082P00LogDown - (1 : Rat)) = N3.frac (169275133861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1268786761637 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2368298389413 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082P00LogDown + (1 : Rat)) = N3.frac (2368298389413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169275133861 : Int) * 1099511627776 * (2368298389413 : Int) = (169275133861 : Int) * 1099511627776 * (2368298389413 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082P00LogDown - (1 : Rat)) / (q11EdgeS002G020082P00LogDown + (1 : Rat))) = N3.frac (169275133861) (2368298389413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082P00LogDown = ((q11EdgeS002G020082P00LogDown - (1 : Rat)) / (q11EdgeS002G020082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082P00LogDown = N3.frac (169275133861) (2368298389413) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt23 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169275133861 : Int) * 2368298389413 = (169275133861 : Int) * 2368298389413 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082P00LogDown = q11EdgeS002G020082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082P00LogH0 : Rat := ((237861210183702088423763129943614065335553348137158510823486015666211640607343589734881046059444021868203381346857465721098572 : Rat) / 237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985)
def q11EdgeS002G020082P00LogH1 : Rat := ((14155407173172954608260702719642284056825281548349943429504872889286878556508999278558468925479206547 : Rat) / 42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065)
def q11EdgeS002G020082P00LogH2 : Rat := ((1515147565230787067570471341092317910680006283742220850406652661233950739552 : Rat) / 7548084230253144390612729321375193819492422192401075474402910275410129880385)
def q11EdgeS002G020082P00LogH3 : Rat := ((38603374655090808040052945810853742749278937033295 : Rat) / 269149696402807452206106165755344958922730965323733)
def q11EdgeS002G020082P00LogH4 : Rat := ((764877734725323986595508 : Rat) / 6855245541584256410592251)
def q11EdgeS002G020082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P00LogP1 : Rat := ((28654070943659468767321 : Rat) / 5608837261296209790484569)
def q11EdgeS002G020082P00LogP2 : Rat := ((821055781644269838936452287162477879237517041 : Rat) / 31459055423704767140973447945429930263695827115761)
def q11EdgeS002G020082P00LogP3 : Rat := ((23526590615936685798543014274294770718807970439850135325405001417161 : Rat) / 176448722265657920819518347772407128247874804497687478622405694749847192009)
def q11EdgeS002G020082P00LogP4 : Rat := ((674132596571482912980509709374051269631907569199841309278783075733366705152486422765395681 : Rat) / 989672168151728326025882602896367199307090717044253531944985519840547208561537491725314272094609121)
def q11EdgeS002G020082P00LogP5 : Rat := ((19316643247592639351727721616188648251491078533558943706486283271310525116166349919880111569399081544723887340601 : Rat) / 5550910133197221922139758981975103932594446022137548240111553986858715304115548705534135209065873894144248420378107237153849)
def q11EdgeS002G020082P00LogP6 : Rat := ((553500466009880124860289100884060941395350043572786462798556251049737243322339882196178516075159634750335858255329280772552418345299921 : Rat) / 31134151589183285306136541134135049299774161441856980585219715427925749336497934652820168102021703849804409215529911081721887038896609855782113456081)
theorem q11EdgeS002G020082P00LogH6_exact : hsum (q11EdgeS002G020082P00LogY ^ 2) 6 0 = q11EdgeS002G020082P00LogH6 := by
  have hBridge1 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt2 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge6 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge8 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082P00LogH5_exact : hsum (q11EdgeS002G020082P00LogY ^ 2) 5 1 = q11EdgeS002G020082P00LogH5 := by
  have hBridge1 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt2 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge6 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge8 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28654070943659468767321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5608837261296209790484569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH6)) = q11EdgeS002G020082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P00LogY ^ 2) 5 0 q11EdgeS002G020082P00LogH6 q11EdgeS002G020082P00LogH5 q11EdgeS002G020082P00LogH6_exact hBridge32
theorem q11EdgeS002G020082P00LogH4_exact : hsum (q11EdgeS002G020082P00LogY ^ 2) 4 2 = q11EdgeS002G020082P00LogH4 := by
  have hBridge1 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt2 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge6 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge8 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P00LogH4 = N3.frac (764877734725323986595508) (6855245541584256410592251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61697209874258307695330259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28654070943659468767321 : Int) * (1 : Int) * (61697209874258307695330259 : Int) = (28654070943659468767321 : Int) * 5608837261296209790484569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH5) = N3.frac (28654070943659468767321) (61697209874258307695330259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61697209874258307695330259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6855245541584256410592251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61697209874258307695330259 + (28654070943659468767321 : Int) * 9) * (6855245541584256410592251 : Int) = (764877734725323986595508 : Int) * 9 * 61697209874258307695330259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH5)) = N3.frac (764877734725323986595508) (6855245541584256410592251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6855245541584256410592251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6855245541584256410592251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (764877734725323986595508 : Int) * 6855245541584256410592251 = (764877734725323986595508 : Int) * 6855245541584256410592251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH5)) = q11EdgeS002G020082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P00LogY ^ 2) 4 1 q11EdgeS002G020082P00LogH5 q11EdgeS002G020082P00LogH4 q11EdgeS002G020082P00LogH5_exact hBridge32
theorem q11EdgeS002G020082P00LogH3_exact : hsum (q11EdgeS002G020082P00LogY ^ 2) 3 3 = q11EdgeS002G020082P00LogH3 := by
  have hBridge1 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt2 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge6 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge8 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P00LogH3 = N3.frac (38603374655090808040052945810853742749278937033295) (269149696402807452206106165755344958922730965323733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P00LogH4 = N3.frac (764877734725323986595508) (6855245541584256410592251) := rfl
  have hInt19 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6855245541584256410592251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38449956628972493172300880822192136988961566474819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28654070943659468767321 : Int) * (764877734725323986595508 : Int) * (38449956628972493172300880822192136988961566474819 : Int) = (21916860874044981107437855523086537188195794068 : Int) * 5608837261296209790484569 * 6855245541584256410592251 := rfl
  have hBridge23 : ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH4) = N3.frac (21916860874044981107437855523086537188195794068) (38449956628972493172300880822192136988961566474819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38449956628972493172300880822192136988961566474819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (269149696402807452206106165755344958922730965323733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38449956628972493172300880822192136988961566474819 + (21916860874044981107437855523086537188195794068 : Int) * 7) * (269149696402807452206106165755344958922730965323733 : Int) = (38603374655090808040052945810853742749278937033295 : Int) * 7 * 38449956628972493172300880822192136988961566474819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH4)) = N3.frac (38603374655090808040052945810853742749278937033295) (269149696402807452206106165755344958922730965323733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (269149696402807452206106165755344958922730965323733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (269149696402807452206106165755344958922730965323733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38603374655090808040052945810853742749278937033295 : Int) * 269149696402807452206106165755344958922730965323733 = (38603374655090808040052945810853742749278937033295 : Int) * 269149696402807452206106165755344958922730965323733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH4)) = q11EdgeS002G020082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P00LogY ^ 2) 3 2 q11EdgeS002G020082P00LogH4 q11EdgeS002G020082P00LogH3 q11EdgeS002G020082P00LogH4_exact hBridge32
theorem q11EdgeS002G020082P00LogH2_exact : hsum (q11EdgeS002G020082P00LogY ^ 2) 2 4 = q11EdgeS002G020082P00LogH2 := by
  have hBridge1 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt2 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge6 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge8 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P00LogH2 = N3.frac (1515147565230787067570471341092317910680006283742220850406652661233950739552) (7548084230253144390612729321375193819492422192401075474402910275410129880385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P00LogH3 = N3.frac (38603374655090808040052945810853742749278937033295) (269149696402807452206106165755344958922730965323733) := rfl
  have hInt19 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (269149696402807452206106165755344958922730965323733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1509616846050628878122545864275038763898484438480215094880582055082025976077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28654070943659468767321 : Int) * (38603374655090808040052945810853742749278937033295 : Int) * (1509616846050628878122545864275038763898484438480215094880582055082025976077 : Int) = (1106143836031637889585095363455829356304369052401151105214121230384952695 : Int) * 5608837261296209790484569 * 269149696402807452206106165755344958922730965323733 := rfl
  have hBridge23 : ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH3) = N3.frac (1106143836031637889585095363455829356304369052401151105214121230384952695) (1509616846050628878122545864275038763898484438480215094880582055082025976077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1509616846050628878122545864275038763898484438480215094880582055082025976077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7548084230253144390612729321375193819492422192401075474402910275410129880385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1509616846050628878122545864275038763898484438480215094880582055082025976077 + (1106143836031637889585095363455829356304369052401151105214121230384952695 : Int) * 5) * (7548084230253144390612729321375193819492422192401075474402910275410129880385 : Int) = (1515147565230787067570471341092317910680006283742220850406652661233950739552 : Int) * 5 * 1509616846050628878122545864275038763898484438480215094880582055082025976077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH3)) = N3.frac (1515147565230787067570471341092317910680006283742220850406652661233950739552) (7548084230253144390612729321375193819492422192401075474402910275410129880385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7548084230253144390612729321375193819492422192401075474402910275410129880385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7548084230253144390612729321375193819492422192401075474402910275410129880385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1515147565230787067570471341092317910680006283742220850406652661233950739552 : Int) * 7548084230253144390612729321375193819492422192401075474402910275410129880385 = (1515147565230787067570471341092317910680006283742220850406652661233950739552 : Int) * 7548084230253144390612729321375193819492422192401075474402910275410129880385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH3)) = q11EdgeS002G020082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P00LogY ^ 2) 2 3 q11EdgeS002G020082P00LogH3 q11EdgeS002G020082P00LogH2 q11EdgeS002G020082P00LogH3_exact hBridge32
theorem q11EdgeS002G020082P00LogH1_exact : hsum (q11EdgeS002G020082P00LogY ^ 2) 1 5 = q11EdgeS002G020082P00LogH1 := by
  have hBridge1 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt2 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge6 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge8 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P00LogH1 = N3.frac (14155407173172954608260702719642284056825281548349943429504872889286878556508999278558468925479206547) (42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P00LogH2 = N3.frac (1515147565230787067570471341092317910680006283742220850406652661233950739552) (7548084230253144390612729321375193819492422192401075474402910275410129880385) := rfl
  have hInt19 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7548084230253144390612729321375193819492422192401075474402910275410129880385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28654070943659468767321 : Int) * (1515147565230787067570471341092317910680006283742220850406652661233950739552 : Int) * (42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 : Int) = (43415145824235885299043382045936955594543546052254177696746032301297989983372081734543193759780192 : Int) * 5608837261296209790484569 * 7548084230253144390612729321375193819492422192401075474402910275410129880385 := rfl
  have hBridge23 : ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH2) = N3.frac (43415145824235885299043382045936955594543546052254177696746032301297989983372081734543193759780192) (42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 + (43415145824235885299043382045936955594543546052254177696746032301297989983372081734543193759780192 : Int) * 3) * (42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 : Int) = (14155407173172954608260702719642284056825281548349943429504872889286878556508999278558468925479206547 : Int) * 3 * 42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH2)) = N3.frac (14155407173172954608260702719642284056825281548349943429504872889286878556508999278558468925479206547) (42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14155407173172954608260702719642284056825281548349943429504872889286878556508999278558468925479206547 : Int) * 42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 = (14155407173172954608260702719642284056825281548349943429504872889286878556508999278558468925479206547 : Int) * 42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH2)) = q11EdgeS002G020082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P00LogY ^ 2) 1 4 q11EdgeS002G020082P00LogH2 q11EdgeS002G020082P00LogH1 q11EdgeS002G020082P00LogH2_exact hBridge32
theorem q11EdgeS002G020082P00LogH0_exact : hsum (q11EdgeS002G020082P00LogY ^ 2) 0 6 = q11EdgeS002G020082P00LogH0 := by
  have hBridge1 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt2 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge6 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge8 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P00LogH0 = N3.frac (237861210183702088423763129943614065335553348137158510823486015666211640607343589734881046059444021868203381346857465721098572) (237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P00LogH1 = N3.frac (14155407173172954608260702719642284056825281548349943429504872889286878556508999278558468925479206547) (42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065) := rfl
  have hInt19 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28654070943659468767321 : Int) * (14155407173172954608260702719642284056825281548349943429504872889286878556508999278558468925479206547 : Int) * (237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 : Int) = (405610041376483976673440159123508219013157190163391663158428450588819264622895109254151004959416396477198919571767242850587 : Int) * 5608837261296209790484569 * 42335976082046156168884978012789041303692214006893067755424380570956741699576881590471777195158279065 := rfl
  have hBridge23 : ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH1) = N3.frac (405610041376483976673440159123508219013157190163391663158428450588819264622895109254151004959416396477198919571767242850587) (237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 + (405610041376483976673440159123508219013157190163391663158428450588819264622895109254151004959416396477198919571767242850587 : Int) * 1) * (237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 : Int) = (237861210183702088423763129943614065335553348137158510823486015666211640607343589734881046059444021868203381346857465721098572 : Int) * 1 * 237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH1)) = N3.frac (237861210183702088423763129943614065335553348137158510823486015666211640607343589734881046059444021868203381346857465721098572) (237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237861210183702088423763129943614065335553348137158510823486015666211640607343589734881046059444021868203381346857465721098572 : Int) * 237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 = (237861210183702088423763129943614065335553348137158510823486015666211640607343589734881046059444021868203381346857465721098572 : Int) * 237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P00LogY ^ 2) * q11EdgeS002G020082P00LogH1)) = q11EdgeS002G020082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P00LogY ^ 2) 0 5 q11EdgeS002G020082P00LogH1 q11EdgeS002G020082P00LogH0 q11EdgeS002G020082P00LogH1_exact hBridge32
theorem q11EdgeS002G020082P00LogP0_exact : (q11EdgeS002G020082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P00LogP0 := by
  have hBridge1 : q11EdgeS002G020082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082P00LogP1_exact : (q11EdgeS002G020082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P00LogP1 := by
  have hBridge1 : q11EdgeS002G020082P00LogP1 = N3.frac (28654070943659468767321) (5608837261296209790484569) := rfl
  have hBridge2 : q11EdgeS002G020082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt4 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge8 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge10 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28654070943659468767321 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 1 * 5608837261296209790484569 := rfl
  have hBridge15 : (q11EdgeS002G020082P00LogP0 * (q11EdgeS002G020082P00LogY ^ 2)) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28654070943659468767321 : Int) * 5608837261296209790484569 = (28654070943659468767321 : Int) * 5608837261296209790484569 := rfl
  have hBridge19 : (q11EdgeS002G020082P00LogP0 * (q11EdgeS002G020082P00LogY ^ 2)) = q11EdgeS002G020082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P00LogY ^ 2) 0 q11EdgeS002G020082P00LogP0 q11EdgeS002G020082P00LogP1 q11EdgeS002G020082P00LogP0_exact hBridge19
theorem q11EdgeS002G020082P00LogP2_exact : (q11EdgeS002G020082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P00LogP2 := by
  have hBridge1 : q11EdgeS002G020082P00LogP2 = N3.frac (821055781644269838936452287162477879237517041) (31459055423704767140973447945429930263695827115761) := rfl
  have hBridge2 : q11EdgeS002G020082P00LogP1 = N3.frac (28654070943659468767321) (5608837261296209790484569) := rfl
  have hBridge3 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt4 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge8 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge10 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge9.trans hBridge8
  have hInt11 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31459055423704767140973447945429930263695827115761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28654070943659468767321 : Int) * (28654070943659468767321 : Int) * (31459055423704767140973447945429930263695827115761 : Int) = (821055781644269838936452287162477879237517041 : Int) * 5608837261296209790484569 * 5608837261296209790484569 := rfl
  have hBridge15 : (q11EdgeS002G020082P00LogP1 * (q11EdgeS002G020082P00LogY ^ 2)) = N3.frac (821055781644269838936452287162477879237517041) (31459055423704767140973447945429930263695827115761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31459055423704767140973447945429930263695827115761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31459055423704767140973447945429930263695827115761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (821055781644269838936452287162477879237517041 : Int) * 31459055423704767140973447945429930263695827115761 = (821055781644269838936452287162477879237517041 : Int) * 31459055423704767140973447945429930263695827115761 := rfl
  have hBridge19 : (q11EdgeS002G020082P00LogP1 * (q11EdgeS002G020082P00LogY ^ 2)) = q11EdgeS002G020082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P00LogY ^ 2) 1 q11EdgeS002G020082P00LogP1 q11EdgeS002G020082P00LogP2 q11EdgeS002G020082P00LogP1_exact hBridge19
theorem q11EdgeS002G020082P00LogP3_exact : (q11EdgeS002G020082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P00LogP3 := by
  have hBridge1 : q11EdgeS002G020082P00LogP3 = N3.frac (23526590615936685798543014274294770718807970439850135325405001417161) (176448722265657920819518347772407128247874804497687478622405694749847192009) := rfl
  have hBridge2 : q11EdgeS002G020082P00LogP2 = N3.frac (821055781644269838936452287162477879237517041) (31459055423704767140973447945429930263695827115761) := rfl
  have hBridge3 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt4 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge8 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge10 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge9.trans hBridge8
  have hInt11 : (31459055423704767140973447945429930263695827115761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176448722265657920819518347772407128247874804497687478622405694749847192009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (821055781644269838936452287162477879237517041 : Int) * (28654070943659468767321 : Int) * (176448722265657920819518347772407128247874804497687478622405694749847192009 : Int) = (23526590615936685798543014274294770718807970439850135325405001417161 : Int) * 31459055423704767140973447945429930263695827115761 * 5608837261296209790484569 := rfl
  have hBridge15 : (q11EdgeS002G020082P00LogP2 * (q11EdgeS002G020082P00LogY ^ 2)) = N3.frac (23526590615936685798543014274294770718807970439850135325405001417161) (176448722265657920819518347772407128247874804497687478622405694749847192009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176448722265657920819518347772407128247874804497687478622405694749847192009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176448722265657920819518347772407128247874804497687478622405694749847192009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23526590615936685798543014274294770718807970439850135325405001417161 : Int) * 176448722265657920819518347772407128247874804497687478622405694749847192009 = (23526590615936685798543014274294770718807970439850135325405001417161 : Int) * 176448722265657920819518347772407128247874804497687478622405694749847192009 := rfl
  have hBridge19 : (q11EdgeS002G020082P00LogP2 * (q11EdgeS002G020082P00LogY ^ 2)) = q11EdgeS002G020082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P00LogY ^ 2) 2 q11EdgeS002G020082P00LogP2 q11EdgeS002G020082P00LogP3 q11EdgeS002G020082P00LogP2_exact hBridge19
theorem q11EdgeS002G020082P00LogP4_exact : (q11EdgeS002G020082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P00LogP4 := by
  have hBridge1 : q11EdgeS002G020082P00LogP4 = N3.frac (674132596571482912980509709374051269631907569199841309278783075733366705152486422765395681) (989672168151728326025882602896367199307090717044253531944985519840547208561537491725314272094609121) := rfl
  have hBridge2 : q11EdgeS002G020082P00LogP3 = N3.frac (23526590615936685798543014274294770718807970439850135325405001417161) (176448722265657920819518347772407128247874804497687478622405694749847192009) := rfl
  have hBridge3 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt4 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge8 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge10 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge9.trans hBridge8
  have hInt11 : (176448722265657920819518347772407128247874804497687478622405694749847192009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (989672168151728326025882602896367199307090717044253531944985519840547208561537491725314272094609121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23526590615936685798543014274294770718807970439850135325405001417161 : Int) * (28654070943659468767321 : Int) * (989672168151728326025882602896367199307090717044253531944985519840547208561537491725314272094609121 : Int) = (674132596571482912980509709374051269631907569199841309278783075733366705152486422765395681 : Int) * 176448722265657920819518347772407128247874804497687478622405694749847192009 * 5608837261296209790484569 := rfl
  have hBridge15 : (q11EdgeS002G020082P00LogP3 * (q11EdgeS002G020082P00LogY ^ 2)) = N3.frac (674132596571482912980509709374051269631907569199841309278783075733366705152486422765395681) (989672168151728326025882602896367199307090717044253531944985519840547208561537491725314272094609121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (989672168151728326025882602896367199307090717044253531944985519840547208561537491725314272094609121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (989672168151728326025882602896367199307090717044253531944985519840547208561537491725314272094609121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (674132596571482912980509709374051269631907569199841309278783075733366705152486422765395681 : Int) * 989672168151728326025882602896367199307090717044253531944985519840547208561537491725314272094609121 = (674132596571482912980509709374051269631907569199841309278783075733366705152486422765395681 : Int) * 989672168151728326025882602896367199307090717044253531944985519840547208561537491725314272094609121 := rfl
  have hBridge19 : (q11EdgeS002G020082P00LogP3 * (q11EdgeS002G020082P00LogY ^ 2)) = q11EdgeS002G020082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P00LogY ^ 2) 3 q11EdgeS002G020082P00LogP3 q11EdgeS002G020082P00LogP4 q11EdgeS002G020082P00LogP3_exact hBridge19
theorem q11EdgeS002G020082P00LogP5_exact : (q11EdgeS002G020082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P00LogP5 := by
  have hBridge1 : q11EdgeS002G020082P00LogP5 = N3.frac (19316643247592639351727721616188648251491078533558943706486283271310525116166349919880111569399081544723887340601) (5550910133197221922139758981975103932594446022137548240111553986858715304115548705534135209065873894144248420378107237153849) := rfl
  have hBridge2 : q11EdgeS002G020082P00LogP4 = N3.frac (674132596571482912980509709374051269631907569199841309278783075733366705152486422765395681) (989672168151728326025882602896367199307090717044253531944985519840547208561537491725314272094609121) := rfl
  have hBridge3 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt4 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge8 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge10 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge9.trans hBridge8
  have hInt11 : (989672168151728326025882602896367199307090717044253531944985519840547208561537491725314272094609121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5550910133197221922139758981975103932594446022137548240111553986858715304115548705534135209065873894144248420378107237153849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (674132596571482912980509709374051269631907569199841309278783075733366705152486422765395681 : Int) * (28654070943659468767321 : Int) * (5550910133197221922139758981975103932594446022137548240111553986858715304115548705534135209065873894144248420378107237153849 : Int) = (19316643247592639351727721616188648251491078533558943706486283271310525116166349919880111569399081544723887340601 : Int) * 989672168151728326025882602896367199307090717044253531944985519840547208561537491725314272094609121 * 5608837261296209790484569 := rfl
  have hBridge15 : (q11EdgeS002G020082P00LogP4 * (q11EdgeS002G020082P00LogY ^ 2)) = N3.frac (19316643247592639351727721616188648251491078533558943706486283271310525116166349919880111569399081544723887340601) (5550910133197221922139758981975103932594446022137548240111553986858715304115548705534135209065873894144248420378107237153849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5550910133197221922139758981975103932594446022137548240111553986858715304115548705534135209065873894144248420378107237153849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5550910133197221922139758981975103932594446022137548240111553986858715304115548705534135209065873894144248420378107237153849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19316643247592639351727721616188648251491078533558943706486283271310525116166349919880111569399081544723887340601 : Int) * 5550910133197221922139758981975103932594446022137548240111553986858715304115548705534135209065873894144248420378107237153849 = (19316643247592639351727721616188648251491078533558943706486283271310525116166349919880111569399081544723887340601 : Int) * 5550910133197221922139758981975103932594446022137548240111553986858715304115548705534135209065873894144248420378107237153849 := rfl
  have hBridge19 : (q11EdgeS002G020082P00LogP4 * (q11EdgeS002G020082P00LogY ^ 2)) = q11EdgeS002G020082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P00LogY ^ 2) 4 q11EdgeS002G020082P00LogP4 q11EdgeS002G020082P00LogP5 q11EdgeS002G020082P00LogP4_exact hBridge19
theorem q11EdgeS002G020082P00LogP6_exact : (q11EdgeS002G020082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P00LogP6 := by
  have hBridge1 : q11EdgeS002G020082P00LogP6 = N3.frac (553500466009880124860289100884060941395350043572786462798556251049737243322339882196178516075159634750335858255329280772552418345299921) (31134151589183285306136541134135049299774161441856980585219715427925749336497934652820168102021703849804409215529911081721887038896609855782113456081) := rfl
  have hBridge2 : q11EdgeS002G020082P00LogP5 = N3.frac (19316643247592639351727721616188648251491078533558943706486283271310525116166349919880111569399081544723887340601) (5550910133197221922139758981975103932594446022137548240111553986858715304115548705534135209065873894144248420378107237153849) := rfl
  have hBridge3 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hInt4 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge8 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge10 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge9.trans hBridge8
  have hInt11 : (5550910133197221922139758981975103932594446022137548240111553986858715304115548705534135209065873894144248420378107237153849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31134151589183285306136541134135049299774161441856980585219715427925749336497934652820168102021703849804409215529911081721887038896609855782113456081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19316643247592639351727721616188648251491078533558943706486283271310525116166349919880111569399081544723887340601 : Int) * (28654070943659468767321 : Int) * (31134151589183285306136541134135049299774161441856980585219715427925749336497934652820168102021703849804409215529911081721887038896609855782113456081 : Int) = (553500466009880124860289100884060941395350043572786462798556251049737243322339882196178516075159634750335858255329280772552418345299921 : Int) * 5550910133197221922139758981975103932594446022137548240111553986858715304115548705534135209065873894144248420378107237153849 * 5608837261296209790484569 := rfl
  have hBridge15 : (q11EdgeS002G020082P00LogP5 * (q11EdgeS002G020082P00LogY ^ 2)) = N3.frac (553500466009880124860289100884060941395350043572786462798556251049737243322339882196178516075159634750335858255329280772552418345299921) (31134151589183285306136541134135049299774161441856980585219715427925749336497934652820168102021703849804409215529911081721887038896609855782113456081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31134151589183285306136541134135049299774161441856980585219715427925749336497934652820168102021703849804409215529911081721887038896609855782113456081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31134151589183285306136541134135049299774161441856980585219715427925749336497934652820168102021703849804409215529911081721887038896609855782113456081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (553500466009880124860289100884060941395350043572786462798556251049737243322339882196178516075159634750335858255329280772552418345299921 : Int) * 31134151589183285306136541134135049299774161441856980585219715427925749336497934652820168102021703849804409215529911081721887038896609855782113456081 = (553500466009880124860289100884060941395350043572786462798556251049737243322339882196178516075159634750335858255329280772552418345299921 : Int) * 31134151589183285306136541134135049299774161441856980585219715427925749336497934652820168102021703849804409215529911081721887038896609855782113456081 := rfl
  have hBridge19 : (q11EdgeS002G020082P00LogP5 * (q11EdgeS002G020082P00LogY ^ 2)) = q11EdgeS002G020082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P00LogY ^ 2) 5 q11EdgeS002G020082P00LogP5 q11EdgeS002G020082P00LogP6 q11EdgeS002G020082P00LogP5_exact hBridge19
def q11EdgeS002G020082P00LogPositive : QI := ⟨((210211421483 : Rat) / 137438953472), ((840845685933 : Rat) / 549755813888)⟩
theorem q11EdgeS002G020082P00LogPositive_exact : logPos q11EdgeS002G020082P00LogArgument q11EdgeS002G020082P00LogK = q11EdgeS002G020082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082P00LogArgument q11EdgeS002G020082P00LogK q11EdgeS002G020082P00LogDown q11EdgeS002G020082P00LogUp q11EdgeS002G020082P00LogY q11EdgeS002G020082P00LogH0 q11EdgeS002G020082P00LogP6 q11EdgeS002G020082P00LogPositive
    q11EdgeS002G020082P00LogDown_exact q11EdgeS002G020082P00LogUp_exact q11EdgeS002G020082P00LogY_exact q11EdgeS002G020082P00LogH0_exact q11EdgeS002G020082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P00LogDown = N3.frac (1268786761637) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082P00LogUp = N3.frac (634393380819) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G020082P00LogY = N3.frac (169275133861) (2368298389413) := rfl
  have hBridge7 : q11EdgeS002G020082P00LogH0 = N3.frac (237861210183702088423763129943614065335553348137158510823486015666211640607343589734881046059444021868203381346857465721098572) (237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985) := rfl
  have hBridge8 : q11EdgeS002G020082P00LogP6 = N3.frac (553500466009880124860289100884060941395350043572786462798556251049737243322339882196178516075159634750335858255329280772552418345299921) (31134151589183285306136541134135049299774161441856980585219715427925749336497934652820168102021703849804409215529911081721887038896609855782113456081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1268786761637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268786761636 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2368298389413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2368298389412 rfl
  have hInt15 : (0 : Int) * 2368298389413 ≤ (169275133861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169275133861 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G020082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169275133861 : Int) * (237861210183702088423763129943614065335553348137158510823486015666211640607343589734881046059444021868203381346857465721098572 : Int) * (562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805 : Int) = (40263988194185627418477762314561608291798192888424241907821012644559518558564509491992254572624093364976338677062127981626179667275946492 : Int) * 2368298389413 * 237455600142325604447089689784490557116540190946995119160327587215622821342720694625626895054484605471726182427285698478247985 := rfl
  have hBridge21 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogH0) = N3.frac (40263988194185627418477762314561608291798192888424241907821012644559518558564509491992254572624093364976338677062127981626179667275946492) (562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (40263988194185627418477762314561608291798192888424241907821012644559518558564509491992254572624093364976338677062127981626179667275946492 : Int) * (562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805 : Int) = (80527976388371254836955524629123216583596385776848483815642025289119037117129018983984509145248186729952677354124255963252359334551892984 : Int) * 1 * 562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogH0)) = N3.frac (80527976388371254836955524629123216583596385776848483815642025289119037117129018983984509145248186729952677354124255963252359334551892984) (562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31134151589183285306136541134135049299774161441856980585219715427925749336497934652820168102021703849804409215529911081721887038896609855782113456081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (73734961064402969022583239013438661653488499967382532963867062240690740236979212016074925434341918296661844000205463202169045697009960806074601503489867410870453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169275133861 : Int) * (553500466009880124860289100884060941395350043572786462798556251049737243322339882196178516075159634750335858255329280772552418345299921 : Int) * (73734961064402969022583239013438661653488499967382532963867062240690740236979212016074925434341918296661844000205463202169045697009960806074601503489867410870453 : Int) = (93693865475948338684288831475308749295979554748735611186994306073982593632266211930497088971274987509306969720879185919406664110039916247467724981 : Int) * 2368298389413 * 31134151589183285306136541134135049299774161441856980585219715427925749336497934652820168102021703849804409215529911081721887038896609855782113456081 := rfl
  have hBridge31 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogP6) = N3.frac (93693865475948338684288831475308749295979554748735611186994306073982593632266211930497088971274987509306969720879185919406664110039916247467724981) (73734961064402969022583239013438661653488499967382532963867062240690740236979212016074925434341918296661844000205463202169045697009960806074601503489867410870453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2368298389413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (169275133861 : Int) * (169275133861 : Int) * (5608837261296209790484569 : Int) = (28654070943659468767321 : Int) * 2368298389413 * 2368298389413 := rfl
  have hBridge36 : (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) = N3.frac (28654070943659468767321) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G020082P00LogY ^ 2) = (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogY) := pow_two q11EdgeS002G020082P00LogY
  have hBridge38 : (q11EdgeS002G020082P00LogY ^ 2) = N3.frac (28654070943659468767321) (5608837261296209790484569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5608837261296209790484569 - (28654070943659468767321 : Int) * 1) * (5608837261296209790484569 : Int) = (5580183190352550321717248 : Int) * 1 * 5608837261296209790484569 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G020082P00LogY ^ 2)) = N3.frac (5580183190352550321717248) (5608837261296209790484569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (73734961064402969022583239013438661653488499967382532963867062240690740236979212016074925434341918296661844000205463202169045697009960806074601503489867410870453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5608837261296209790484569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73358268586632790521717457249651568848083942214470728584876779506689022714970232487076886601093831646014251033901942320846897881752887436470460152129066396286976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5580183190352550321717248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (93693865475948338684288831475308749295979554748735611186994306073982593632266211930497088971274987509306969720879185919406664110039916247467724981 : Int) * 5608837261296209790484569 * (73358268586632790521717457249651568848083942214470728584876779506689022714970232487076886601093831646014251033901942320846897881752887436470460152129066396286976 : Int) = (93693865475948338684288831475308749295979554748735611186994306073982593632266211930497088971274987509306969720879185919406664110039916247467724981 : Int) * 73734961064402969022583239013438661653488499967382532963867062240690740236979212016074925434341918296661844000205463202169045697009960806074601503489867410870453 * (5580183190352550321717248 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogP6) / ((1 : Rat) - (q11EdgeS002G020082P00LogY ^ 2))) = N3.frac (93693865475948338684288831475308749295979554748735611186994306073982593632266211930497088971274987509306969720879185919406664110039916247467724981) (73358268586632790521717457249651568848083942214470728584876779506689022714970232487076886601093831646014251033901942320846897881752887436470460152129066396286976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (73358268586632790521717457249651568848083942214470728584876779506689022714970232487076886601093831646014251033901942320846897881752887436470460152129066396286976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36679134293316395260858728624825784424041971107235364292438389753344511357485116243538443300546915823007125516950971160423448940876443718235230076064533198143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (93693865475948338684288831475308749295979554748735611186994306073982593632266211930497088971274987509306969720879185919406664110039916247467724981 : Int) * (36679134293316395260858728624825784424041971107235364292438389753344511357485116243538443300546915823007125516950971160423448940876443718235230076064533198143488 : Int) = (93693865475948338684288831475308749295979554748735611186994306073982593632266211930497088971274987509306969720879185919406664110039916247467724981 : Int) * 1 * 73358268586632790521717457249651568848083942214470728584876779506689022714970232487076886601093831646014251033901942320846897881752887436470460152129066396286976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogP6) / ((1 : Rat) - (q11EdgeS002G020082P00LogY ^ 2)))) = N3.frac (93693865475948338684288831475308749295979554748735611186994306073982593632266211930497088971274987509306969720879185919406664110039916247467724981) (36679134293316395260858728624825784424041971107235364292438389753344511357485116243538443300546915823007125516950971160423448940876443718235230076064533198143488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G020082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G020082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G020082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G020082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((634393380819 : Int) * 1099511627776 - (1268786761637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G020082P00LogUp - q11EdgeS002G020082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1268786761637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1268786761637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1268786761637 : Int) = (1 : Int) * 1099511627776 * (1268786761637 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G020082P00LogUp - q11EdgeS002G020082P00LogDown) / q11EdgeS002G020082P00LogDown) = N3.frac (1) (1268786761637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36679134293316395260858728624825784424041971107235364292438389753344511357485116243538443300546915823007125516950971160423448940876443718235230076064533198143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((80527976388371254836955524629123216583596385776848483815642025289119037117129018983984509145248186729952677354124255963252359334551892984 : Int) * 36679134293316395260858728624825784424041971107235364292438389753344511357485116243538443300546915823007125516950971160423448940876443718235230076064533198143488 - (93693865475948338684288831475308749295979554748735611186994306073982593632266211930497088971274987509306969720879185919406664110039916247467724981 : Int) * 562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805) * (14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880 : Int) = (2022123870879697510526842666356862062053272647966083141361054820675813390631681779920158750884949400727672780453966019837558448985495936016703460160194582939328459 : Int) * 562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805 * 36679134293316395260858728624825784424041971107235364292438389753344511357485116243538443300546915823007125516950971160423448940876443718235230076064533198143488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogP6) / ((1 : Rat) - (q11EdgeS002G020082P00LogY ^ 2))))) = N3.frac (2022123870879697510526842666356862062053272647966083141361054820675813390631681779920158750884949400727672780453966019837558448985495936016703460160194582939328459) (14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G020082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1346728010456734864752827693992417049718490493420182729014280324462665259612252211929540698119217166124128658678638829876234802459471781875664098671421554688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2022123870879697510526842666356862062053272647966083141361054820675813390631681779920158750884949400727672780453966019837558448985495936016703460160194582939328459 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880) * (1346728010456734864752827693992417049718490493420182729014280324462665259612252211929540698119217166124128658678638829876234802459471781875664098671421554688000000000000000000000 : Int) = (2059806206883376198472028916217503786683372028736639805997865268975167950749431446345519449144810315333239505040635415212603976662685285409795676347162587152425920485556816840667 : Int) * 14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogP6) / ((1 : Rat) - (q11EdgeS002G020082P00LogY ^ 2))))) + ((q11EdgeS002G020082P00LogK : Rat) * L2.lo)) = N3.frac (2059806206883376198472028916217503786683372028736639805997865268975167950749431446345519449144810315333239505040635415212603976662685285409795676347162587152425920485556816840667) (1346728010456734864752827693992417049718490493420182729014280324462665259612252211929540698119217166124128658678638829876234802459471781875664098671421554688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36679134293316395260858728624825784424041971107235364292438389753344511357485116243538443300546915823007125516950971160423448940876443718235230076064533198143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((80527976388371254836955524629123216583596385776848483815642025289119037117129018983984509145248186729952677354124255963252359334551892984 : Int) * 36679134293316395260858728624825784424041971107235364292438389753344511357485116243538443300546915823007125516950971160423448940876443718235230076064533198143488 + (93693865475948338684288831475308749295979554748735611186994306073982593632266211930497088971274987509306969720879185919406664110039916247467724981 : Int) * 562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805) * (14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880 : Int) = (2022123870879769654803259146577648964453508635703041045618211347096427376247358746517255595868135883486180662194348186204243525958653879148068190895705133087563829 : Int) * 562365715374167062584274222691766785485809219562652023959375841728231816937652463173376780552991866021491844951483742691243447889512582805 * 36679134293316395260858728624825784424041971107235364292438389753344511357485116243538443300546915823007125516950971160423448940876443718235230076064533198143488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogP6) / ((1 : Rat) - (q11EdgeS002G020082P00LogY ^ 2))))) = N3.frac (2022123870879769654803259146577648964453508635703041045618211347096427376247358746517255595868135883486180662194348186204243525958653879148068190895705133087563829) (14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1268786761637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2022123870879769654803259146577648964453508635703041045618211347096427376247358746517255595868135883486180662194348186204243525958653879148068190895705133087563829 : Int) * 1268786761637 + (1 : Int) * 14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880) * (14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880 : Int) = (2022123870890899552379355519023528561137393504766252761525309901870649993363599156098252657399318720659043545898999393866208801316765176022737057906650004771414069 : Int) * 14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880 * 1268786761637 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogP6) / ((1 : Rat) - (q11EdgeS002G020082P00LogY ^ 2))))) + ((q11EdgeS002G020082P00LogUp - q11EdgeS002G020082P00LogDown) / q11EdgeS002G020082P00LogDown)) = N3.frac (2022123870890899552379355519023528561137393504766252761525309901870649993363599156098252657399318720659043545898999393866208801316765176022737057906650004771414069) (14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G020082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1346728010456734864752827693992417049718490493420182729014280324462665259612252211929540698119217166124128658678638829876234802459471781875664098671421554688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2022123870890899552379355519023528561137393504766252761525309901870649993363599156098252657399318720659043545898999393866208801316765176022737057906650004771414069 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880) * (1346728010456734864752827693992417049718490493420182729014280324462665259612252211929540698119217166124128658678638829876234802459471781875664098671421554688000000000000000000000 : Int) = (2059806206884444508435327311953484786003877369106940621024221718001982204865212747489944763119155795244938358226904650748451243716224703420465351547713647208647571291847413856293 : Int) * 14121466702926812175430610520557927003256158876285615252588780055037636872631769753762300670710562591857743324026123896763027842237430831520563579284845281285242880 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogP6) / ((1 : Rat) - (q11EdgeS002G020082P00LogY ^ 2))))) + ((q11EdgeS002G020082P00LogUp - q11EdgeS002G020082P00LogDown) / q11EdgeS002G020082P00LogDown)) + ((q11EdgeS002G020082P00LogK : Rat) * L2.hi)) = N3.frac (2059806206884444508435327311953484786003877369106940621024221718001982204865212747489944763119155795244938358226904650748451243716224703420465351547713647208647571291847413856293) (1346728010456734864752827693992417049718490493420182729014280324462665259612252211929540698119217166124128658678638829876234802459471781875664098671421554688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1346728010456734864752827693992417049718490493420182729014280324462665259612252211929540698119217166124128658678638829876234802459471781875664098671421554688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1681691371864 : Int) * 1346728010456734864752827693992417049718490493420182729014280324462665259612252211929540698119217166124128658678638829876234802459471781875664098671421554688000000000000000000000 ≤ (2059806206883376198472028916217503786683372028736639805997865268975167950749431446345519449144810315333239505040635415212603976662685285409795676347162587152425920485556816840667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 787387852254053692329293805366478741780922963725254579740405764351433695326332925950640233781708341579259079018817212989672116845458145239623804568867961897719982214862803566592 rfl
  have hInt114 : (2059806206883376198472028916217503786683372028736639805997865268975167950749431446345519449144810315333239505040635415212603976662685285409795676347162587152425920485556816840667 : Int) * 1099511627776 < ((1681691371864 : Int)+1) * 1346728010456734864752827693992417049718490493420182729014280324462665259612252211929540698119217166124128658678638829876234802459471781875664098671421554688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 559340158202681172423533888625938307937567529694928149273874560111231564285919285978900464337508824544869579659821616886562685614013636636040294102553592790280017785137196433407 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogP6) / ((1 : Rat) - (q11EdgeS002G020082P00LogY ^ 2))))) + ((q11EdgeS002G020082P00LogK : Rat) * L2.lo))) = N3.frac (1681691371864) 1099511627776 := root129_rdn_cert (1681691371864 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1346728010456734864752827693992417049718490493420182729014280324462665259612252211929540698119217166124128658678638829876234802459471781875664098671421554688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1681691371866 : Int)-1) * 1346728010456734864752827693992417049718490493420182729014280324462665259612252211929540698119217166124128658678638829876234802459471781875664098671421554688000000000000000000000 < (2059806206884444508435327311953484786003877369106940621024221718001982204865212747489944763119155795244938358226904650748451243716224703420465351547713647208647571291847413856293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615279068512856741254352206470038417512808206713731462593837054330774427044409350013578057562405987802461716950750580471538153477092678963075000516047761488157167348653771194367 rfl
  have hInt118 : (2059806206884444508435327311953484786003877369106940621024221718001982204865212747489944763119155795244938358226904650748451243716224703420465351547713647208647571291847413856293 : Int) * 1099511627776 ≤ (1681691371866 : Int) * 1346728010456734864752827693992417049718490493420182729014280324462665259612252211929540698119217166124128658678638829876234802459471781875664098671421554688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 731448941943878123498475487522378632205682286706451266420443270131890832567842861915962640556811178321666941727888249404696648982379102912589098155373793199842832651346228805632 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogP6) / ((1 : Rat) - (q11EdgeS002G020082P00LogY ^ 2))))) + ((q11EdgeS002G020082P00LogUp - q11EdgeS002G020082P00LogDown) / q11EdgeS002G020082P00LogDown)) + ((q11EdgeS002G020082P00LogK : Rat) * L2.hi))) = N3.frac (1681691371866) 1099511627776 := root129_rup_cert (1681691371866 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G020082P00LogPositive.lo = N3.frac (210211421483) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G020082P00LogPositive.hi = N3.frac (840845685933) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1681691371864 : Int) * 137438953472 = (210211421483 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogP6) / ((1 : Rat) - (q11EdgeS002G020082P00LogY ^ 2))))) + ((q11EdgeS002G020082P00LogK : Rat) * L2.lo))) = q11EdgeS002G020082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1681691371866 : Int) * 549755813888 = (840845685933 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P00LogY * q11EdgeS002G020082P00LogP6) / ((1 : Rat) - (q11EdgeS002G020082P00LogY ^ 2))))) + ((q11EdgeS002G020082P00LogUp - q11EdgeS002G020082P00LogDown) / q11EdgeS002G020082P00LogDown)) + ((q11EdgeS002G020082P00LogK : Rat) * L2.hi))) = q11EdgeS002G020082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G020082P00LogValue : QI := ⟨((210211421483 : Rat) / 137438953472), ((840845685933 : Rat) / 549755813888)⟩
theorem q11EdgeS002G020082P00LogValue_exact : logI q11EdgeS002G020082P00LogArgument = q11EdgeS002G020082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082P00LogArgument q11EdgeS002G020082P00LogK q11EdgeS002G020082P00LogPositive q11EdgeS002G020082P00LogValue q11EdgeS002G020082P00LogK_exact q11EdgeS002G020082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P00LogArgument = N3.frac (7298520937775310988671522854801312623321921) (1581197266413077471910230259690948025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt7 : (0 : Int) * 1581197266413077471910230259690948025000000 < (7298520937775310988671522854801312623321921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7298520937775310988671522854801312623321920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P00LogPositive.lo = N3.frac (210211421483) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G020082P00LogPositive.hi = N3.frac (840845685933) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G020082P00LogValue.lo = N3.frac (210211421483) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G020082P00LogValue.hi = N3.frac (840845685933) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (210211421483 : Int) * 137438953472 = (210211421483 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G020082P00LogPositive.lo = q11EdgeS002G020082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (840845685933 : Int) * 549755813888 = (840845685933 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G020082P00LogPositive.hi = q11EdgeS002G020082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082P00AtanMagnitude : Rat := ((2692515842339165986911 : Rat) / 221086807675000000000)
def q11EdgeS002G020082P00AtanReduced : Rat := ((221086807675000000000 : Rat) / 2692515842339165986911)
def q11EdgeS002G020082P00AtanRatio : Rat := ((221086807675000000000 : Rat) / 2692515842339165986911)
def q11EdgeS002G020082P00AtanDown : Rat := ((22570667177 : Rat) / 274877906944)
def q11EdgeS002G020082P00AtanUp : Rat := ((90282668709 : Rat) / 1099511627776)
def q11EdgeS002G020082P00AtanIndex : Nat := 0
theorem q11EdgeS002G020082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082P00AtanArgument = q11EdgeS002G020082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082P00AtanArgument = N3.frac (2692515842339165986911) (221086807675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (0 : Int) * 221086807675000000000 ≤ (2692515842339165986911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2692515842339165986911 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082P00AtanMagnitude = N3.frac (2692515842339165986911) (221086807675000000000) := rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2692515842339165986911 : Int) * 221086807675000000000 = (2692515842339165986911 : Int) * 221086807675000000000 := rfl
  have hBridge11 : q11EdgeS002G020082P00AtanArgument = q11EdgeS002G020082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082P00AtanMagnitude = q11EdgeS002G020082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G020082P00AtanMagnitude = N3.frac (2692515842339165986911) (221086807675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (1 : Int) * 221086807675000000000 < (2692515842339165986911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2471429034664165986910 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2692515842339165986911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2692515842339165986911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 221086807675000000000 * (2692515842339165986911 : Int) = (221086807675000000000 : Int) * 1 * (2692515842339165986911 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082P00AtanMagnitude) = N3.frac (221086807675000000000) (2692515842339165986911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082P00AtanReduced = N3.frac (221086807675000000000) (2692515842339165986911) := rfl
  have hInt14 : (2692515842339165986911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2692515842339165986911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (221086807675000000000 : Int) * 2692515842339165986911 = (221086807675000000000 : Int) * 2692515842339165986911 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082P00AtanMagnitude) = q11EdgeS002G020082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082P00AtanIndex_exact : atIdx q11EdgeS002G020082P00AtanReduced = q11EdgeS002G020082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G020082P00AtanReduced = N3.frac (221086807675000000000) (2692515842339165986911) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2692515842339165986911 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2692515842339165986910 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (221086807675000000000 : Int) * 8 < (1 : Int) * 2692515842339165986911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923821380939165986910 rfl
  have hBridge13 : q11EdgeS002G020082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G020082P00AtanIndex]
theorem q11EdgeS002G020082P00AtanRatio_exact : (q11EdgeS002G020082P00AtanReduced - (q11EdgeS002G020082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082P00AtanReduced * ((q11EdgeS002G020082P00AtanIndex : Rat) / 4)) = q11EdgeS002G020082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G020082P00AtanReduced = N3.frac (221086807675000000000) (2692515842339165986911) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G020082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G020082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G020082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2692515842339165986911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2692515842339165986911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((221086807675000000000 : Int) * 1 - (0 : Int) * 2692515842339165986911) * (2692515842339165986911 : Int) = (221086807675000000000 : Int) * 2692515842339165986911 * 1 := rfl
  have hBridge16 : (q11EdgeS002G020082P00AtanReduced - ((q11EdgeS002G020082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (221086807675000000000) (2692515842339165986911) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2692515842339165986911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221086807675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2692515842339165986911 * 1 := rfl
  have hBridge22 : (q11EdgeS002G020082P00AtanReduced * ((q11EdgeS002G020082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082P00AtanReduced * ((q11EdgeS002G020082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2692515842339165986911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2692515842339165986911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (221086807675000000000 : Int) * 1 * (2692515842339165986911 : Int) = (221086807675000000000 : Int) * 2692515842339165986911 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P00AtanReduced - ((q11EdgeS002G020082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P00AtanReduced * ((q11EdgeS002G020082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (221086807675000000000) (2692515842339165986911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082P00AtanRatio = N3.frac (221086807675000000000) (2692515842339165986911) := rfl
  have hInt35 : (2692515842339165986911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2692515842339165986911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (221086807675000000000 : Int) * 2692515842339165986911 = (221086807675000000000 : Int) * 2692515842339165986911 := rfl
  have hBridge38 : ((q11EdgeS002G020082P00AtanReduced - ((q11EdgeS002G020082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P00AtanReduced * ((q11EdgeS002G020082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082P00AtanDown_exact : rdn q11EdgeS002G020082P00AtanRatio = q11EdgeS002G020082P00AtanDown := by
  have hBridge1 : q11EdgeS002G020082P00AtanRatio = N3.frac (221086807675000000000) (2692515842339165986911) := rfl
  have hInt2 : 0 < (2692515842339165986911 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (90282668708 : Int) * 2692515842339165986911 ≤ (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1590217411492322719012 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 < ((90282668708 : Int)+1) * 2692515842339165986911 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1102298430846843267898 rfl
  have hBridge5 : (rdn q11EdgeS002G020082P00AtanRatio) = N3.frac (90282668708) 1099511627776 := root129_rdn_cert (90282668708 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90282668708 : Int) * 274877906944 = (22570667177 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082P00AtanRatio) = q11EdgeS002G020082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082P00AtanUp_exact : rup q11EdgeS002G020082P00AtanRatio = q11EdgeS002G020082P00AtanUp := by
  have hBridge1 : q11EdgeS002G020082P00AtanRatio = N3.frac (221086807675000000000) (2692515842339165986911) := rfl
  have hInt2 : 0 < (2692515842339165986911 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((90282668709 : Int)-1) * 2692515842339165986911 < (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1590217411492322719011 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 ≤ (90282668709 : Int) * 2692515842339165986911 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1102298430846843267899 rfl
  have hBridge5 : (rup q11EdgeS002G020082P00AtanRatio) = N3.frac (90282668709) 1099511627776 := root129_rup_cert (90282668709 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P00AtanUp = N3.frac (90282668709) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90282668709 : Int) * 1099511627776 = (90282668709 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082P00AtanRatio) = q11EdgeS002G020082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082P00AtanH0 : Rat := ((8513896787042083444945728469459573806876678668676102859578366990211200923359470677062053782429956786961795137348430293 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G020082P00AtanH1 : Rat := ((37492868048243523621126135615198122586953535434691469792083461785051170829638468957374198299643 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G020082P00AtanH2 : Rat := ((297499758389881012966516025928546108992686473327316470442107409391993653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G020082P00AtanH3 : Rat := ((562242566064366987079200586074117481111199827999 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G020082P00AtanH4 : Rat := ((826551585833723411266535 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G020082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P00AtanP1 : Rat := ((509435016814905149329 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G020082P00AtanP2 : Rat := ((259524036357202692237873410930919789150241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G020082P00AtanP3 : Rat := ((132210631825503608837575202006392758804529421919654336121338289 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G020082P00AtanP4 : Rat := ((67352725447134664846871322665742551281156418454339185527453311815149161060870358081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G020082P00AtanP5 : Rat := ((34311836820690737928632942164375761379171416638229189692945231694069078601230794981637595506707006877649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G020082P00AtanP6 : Rat := ((17479651167698867715842196138295672507499622992600707728757222192047989853797133802340687600865580735380801218065188377447521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G020082P00AtanH6_exact : hsum (-q11EdgeS002G020082P00AtanDown ^ 2) 6 0 = q11EdgeS002G020082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge8 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (-509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082P00AtanH5_exact : hsum (-q11EdgeS002G020082P00AtanDown ^ 2) 5 1 = q11EdgeS002G020082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge8 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (-509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-509435016814905149329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH6)) = q11EdgeS002G020082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P00AtanDown ^ 2) 5 0 q11EdgeS002G020082P00AtanH6 q11EdgeS002G020082P00AtanH5 q11EdgeS002G020082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3bc4e52676326565 : q11EdgeS002G020082P00AtanH4 = N3.frac (826551585833723411266535) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanH4_exact : hsum (-q11EdgeS002G020082P00AtanDown ^ 2) 4 2 = q11EdgeS002G020082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge8 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (-509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P00AtanH4 = N3.frac (826551585833723411266535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3bc4e52676326565
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-509435016814905149329 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-509435016814905149329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH5) = N3.frac (-509435016814905149329) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-509435016814905149329 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826551585833723411266535 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH5)) = N3.frac (826551585833723411266535) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826551585833723411266535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826551585833723411266535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH5)) = q11EdgeS002G020082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P00AtanDown ^ 2) 4 1 q11EdgeS002G020082P00AtanH5 q11EdgeS002G020082P00AtanH4 q11EdgeS002G020082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_97975d765da75cc8 : q11EdgeS002G020082P00AtanH3 = N3.frac (562242566064366987079200586074117481111199827999) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanH3_exact : hsum (-q11EdgeS002G020082P00AtanDown ^ 2) 3 3 = q11EdgeS002G020082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge8 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (-509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P00AtanH3 = N3.frac (562242566064366987079200586074117481111199827999) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_97975d765da75cc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P00AtanH4 = N3.frac (826551585833723411266535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3bc4e52676326565
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-509435016814905149329 : Int) * (826551585833723411266535 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-421074321027589402840093975411798985195405015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH4) = N3.frac (-421074321027589402840093975411798985195405015) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-421074321027589402840093975411798985195405015 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562242566064366987079200586074117481111199827999 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH4)) = N3.frac (562242566064366987079200586074117481111199827999) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562242566064366987079200586074117481111199827999 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562242566064366987079200586074117481111199827999 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH4)) = q11EdgeS002G020082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P00AtanDown ^ 2) 3 2 q11EdgeS002G020082P00AtanH4 q11EdgeS002G020082P00AtanH3 q11EdgeS002G020082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec6b54ee146bcfff : q11EdgeS002G020082P00AtanH2 = N3.frac (297499758389881012966516025928546108992686473327316470442107409391993653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanH2_exact : hsum (-q11EdgeS002G020082P00AtanDown ^ 2) 2 4 = q11EdgeS002G020082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge8 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (-509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P00AtanH2 = N3.frac (297499758389881012966516025928546108992686473327316470442107409391993653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ec6b54ee146bcfff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P00AtanH3 = N3.frac (562242566064366987079200586074117481111199827999) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_97975d765da75cc8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-509435016814905149329 : Int) * (562242566064366987079200586074117481111199827999 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-286426051097056215350367471265511183320436805962679445673884210262671 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH3) = N3.frac (-286426051097056215350367471265511183320436805962679445673884210262671) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-286426051097056215350367471265511183320436805962679445673884210262671 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297499758389881012966516025928546108992686473327316470442107409391993653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH3)) = N3.frac (297499758389881012966516025928546108992686473327316470442107409391993653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297499758389881012966516025928546108992686473327316470442107409391993653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297499758389881012966516025928546108992686473327316470442107409391993653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH3)) = q11EdgeS002G020082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P00AtanDown ^ 2) 2 3 q11EdgeS002G020082P00AtanH3 q11EdgeS002G020082P00AtanH2 q11EdgeS002G020082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6b761a21c8422954 : q11EdgeS002G020082P00AtanH1 = N3.frac (37492868048243523621126135615198122586953535434691469792083461785051170829638468957374198299643) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanH1_exact : hsum (-q11EdgeS002G020082P00AtanDown ^ 2) 1 5 = q11EdgeS002G020082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge8 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (-509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P00AtanH1 = N3.frac (37492868048243523621126135615198122586953535434691469792083461785051170829638468957374198299643) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6b761a21c8422954
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P00AtanH2 = N3.frac (297499758389881012966516025928546108992686473327316470442107409391993653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ec6b54ee146bcfff
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-509435016814905149329 : Int) * (297499758389881012966516025928546108992686473327316470442107409391993653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-151556794417779253114740706607185829277600480255032119672413719017795589987993372894985208837 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH2) = N3.frac (-151556794417779253114740706607185829277600480255032119672413719017795589987993372894985208837) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-151556794417779253114740706607185829277600480255032119672413719017795589987993372894985208837 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37492868048243523621126135615198122586953535434691469792083461785051170829638468957374198299643 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH2)) = N3.frac (37492868048243523621126135615198122586953535434691469792083461785051170829638468957374198299643) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37492868048243523621126135615198122586953535434691469792083461785051170829638468957374198299643 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37492868048243523621126135615198122586953535434691469792083461785051170829638468957374198299643 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH2)) = q11EdgeS002G020082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P00AtanDown ^ 2) 1 4 q11EdgeS002G020082P00AtanH2 q11EdgeS002G020082P00AtanH1 q11EdgeS002G020082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e1d2ff640f76665c : q11EdgeS002G020082P00AtanH0 = N3.frac (8513896787042083444945728469459573806876678668676102859578366990211200923359470677062053782429956786961795137348430293) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanH0_exact : hsum (-q11EdgeS002G020082P00AtanDown ^ 2) 0 6 = q11EdgeS002G020082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge8 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (-509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P00AtanH0 = N3.frac (8513896787042083444945728469459573806876678668676102859578366990211200923359470677062053782429956786961795137348430293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e1d2ff640f76665c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P00AtanH1 = N3.frac (37492868048243523621126135615198122586953535434691469792083461785051170829638468957374198299643) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6b761a21c8422954
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-509435016814905149329 : Int) * (37492868048243523621126135615198122586953535434691469792083461785051170829638468957374198299643 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-19100179864595959463451152227777557785902367084070434449185300145763197780393995972348253393557756500390236802389547 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH1) = N3.frac (-19100179864595959463451152227777557785902367084070434449185300145763197780393995972348253393557756500390236802389547) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-19100179864595959463451152227777557785902367084070434449185300145763197780393995972348253393557756500390236802389547 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8513896787042083444945728469459573806876678668676102859578366990211200923359470677062053782429956786961795137348430293 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH1)) = N3.frac (8513896787042083444945728469459573806876678668676102859578366990211200923359470677062053782429956786961795137348430293) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8513896787042083444945728469459573806876678668676102859578366990211200923359470677062053782429956786961795137348430293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8513896787042083444945728469459573806876678668676102859578366990211200923359470677062053782429956786961795137348430293 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P00AtanDown ^ 2)) * q11EdgeS002G020082P00AtanH1)) = q11EdgeS002G020082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P00AtanDown ^ 2) 0 5 q11EdgeS002G020082P00AtanH1 q11EdgeS002G020082P00AtanH0 q11EdgeS002G020082P00AtanH1_exact hBridge33
theorem q11EdgeS002G020082P00AtanP0_exact : (q11EdgeS002G020082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G020082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b069f4f1559da5f4 : q11EdgeS002G020082P00AtanP1 = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanP1_exact : (q11EdgeS002G020082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G020082P00AtanP1 = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b069f4f1559da5f4
  have hBridge2 : q11EdgeS002G020082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge10 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (509435016814905149329 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P00AtanP0 * (q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (509435016814905149329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (509435016814905149329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P00AtanP0 * (q11EdgeS002G020082P00AtanDown ^ 2)) = q11EdgeS002G020082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P00AtanDown ^ 2) 0 q11EdgeS002G020082P00AtanP0 q11EdgeS002G020082P00AtanP1 q11EdgeS002G020082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d21f01948dd10c8d : q11EdgeS002G020082P00AtanP2 = N3.frac (259524036357202692237873410930919789150241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanP2_exact : (q11EdgeS002G020082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G020082P00AtanP2 = N3.frac (259524036357202692237873410930919789150241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d21f01948dd10c8d
  have hBridge2 : q11EdgeS002G020082P00AtanP1 = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b069f4f1559da5f4
  have hBridge3 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge10 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (509435016814905149329 : Int) * (509435016814905149329 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (259524036357202692237873410930919789150241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P00AtanP1 * (q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (259524036357202692237873410930919789150241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259524036357202692237873410930919789150241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (259524036357202692237873410930919789150241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P00AtanP1 * (q11EdgeS002G020082P00AtanDown ^ 2)) = q11EdgeS002G020082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P00AtanDown ^ 2) 1 q11EdgeS002G020082P00AtanP1 q11EdgeS002G020082P00AtanP2 q11EdgeS002G020082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e7d23b04c6aeebec : q11EdgeS002G020082P00AtanP3 = N3.frac (132210631825503608837575202006392758804529421919654336121338289) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanP3_exact : (q11EdgeS002G020082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G020082P00AtanP3 = N3.frac (132210631825503608837575202006392758804529421919654336121338289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e7d23b04c6aeebec
  have hBridge2 : q11EdgeS002G020082P00AtanP2 = N3.frac (259524036357202692237873410930919789150241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d21f01948dd10c8d
  have hBridge3 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge10 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259524036357202692237873410930919789150241 : Int) * (509435016814905149329 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (132210631825503608837575202006392758804529421919654336121338289 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P00AtanP2 * (q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (132210631825503608837575202006392758804529421919654336121338289) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132210631825503608837575202006392758804529421919654336121338289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (132210631825503608837575202006392758804529421919654336121338289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P00AtanP2 * (q11EdgeS002G020082P00AtanDown ^ 2)) = q11EdgeS002G020082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P00AtanDown ^ 2) 2 q11EdgeS002G020082P00AtanP2 q11EdgeS002G020082P00AtanP3 q11EdgeS002G020082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98cddb310af1cf61 : q11EdgeS002G020082P00AtanP4 = N3.frac (67352725447134664846871322665742551281156418454339185527453311815149161060870358081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanP4_exact : (q11EdgeS002G020082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G020082P00AtanP4 = N3.frac (67352725447134664846871322665742551281156418454339185527453311815149161060870358081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_98cddb310af1cf61
  have hBridge2 : q11EdgeS002G020082P00AtanP3 = N3.frac (132210631825503608837575202006392758804529421919654336121338289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e7d23b04c6aeebec
  have hBridge3 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge10 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132210631825503608837575202006392758804529421919654336121338289 : Int) * (509435016814905149329 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (67352725447134664846871322665742551281156418454339185527453311815149161060870358081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P00AtanP3 * (q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (67352725447134664846871322665742551281156418454339185527453311815149161060870358081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67352725447134664846871322665742551281156418454339185527453311815149161060870358081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (67352725447134664846871322665742551281156418454339185527453311815149161060870358081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P00AtanP3 * (q11EdgeS002G020082P00AtanDown ^ 2)) = q11EdgeS002G020082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P00AtanDown ^ 2) 3 q11EdgeS002G020082P00AtanP3 q11EdgeS002G020082P00AtanP4 q11EdgeS002G020082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ea2793875aaab329 : q11EdgeS002G020082P00AtanP5 = N3.frac (34311836820690737928632942164375761379171416638229189692945231694069078601230794981637595506707006877649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanP5_exact : (q11EdgeS002G020082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G020082P00AtanP5 = N3.frac (34311836820690737928632942164375761379171416638229189692945231694069078601230794981637595506707006877649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea2793875aaab329
  have hBridge2 : q11EdgeS002G020082P00AtanP4 = N3.frac (67352725447134664846871322665742551281156418454339185527453311815149161060870358081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_98cddb310af1cf61
  have hBridge3 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge10 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67352725447134664846871322665742551281156418454339185527453311815149161060870358081 : Int) * (509435016814905149329 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (34311836820690737928632942164375761379171416638229189692945231694069078601230794981637595506707006877649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P00AtanP4 * (q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (34311836820690737928632942164375761379171416638229189692945231694069078601230794981637595506707006877649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34311836820690737928632942164375761379171416638229189692945231694069078601230794981637595506707006877649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (34311836820690737928632942164375761379171416638229189692945231694069078601230794981637595506707006877649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P00AtanP4 * (q11EdgeS002G020082P00AtanDown ^ 2)) = q11EdgeS002G020082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P00AtanDown ^ 2) 4 q11EdgeS002G020082P00AtanP4 q11EdgeS002G020082P00AtanP5 q11EdgeS002G020082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f65ecffdce1fbbcd : q11EdgeS002G020082P00AtanP6 = N3.frac (17479651167698867715842196138295672507499622992600707728757222192047989853797133802340687600865580735380801218065188377447521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanP6_exact : (q11EdgeS002G020082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G020082P00AtanP6 = N3.frac (17479651167698867715842196138295672507499622992600707728757222192047989853797133802340687600865580735380801218065188377447521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f65ecffdce1fbbcd
  have hBridge2 : q11EdgeS002G020082P00AtanP5 = N3.frac (34311836820690737928632942164375761379171416638229189692945231694069078601230794981637595506707006877649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea2793875aaab329
  have hBridge3 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22570667177 : Int) * (22570667177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (509435016814905149329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P00AtanDown ^ 2) = (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanDown) := pow_two q11EdgeS002G020082P00AtanDown
  have hBridge10 : (q11EdgeS002G020082P00AtanDown ^ 2) = N3.frac (509435016814905149329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34311836820690737928632942164375761379171416638229189692945231694069078601230794981637595506707006877649 : Int) * (509435016814905149329 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (17479651167698867715842196138295672507499622992600707728757222192047989853797133802340687600865580735380801218065188377447521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P00AtanP5 * (q11EdgeS002G020082P00AtanDown ^ 2)) = N3.frac (17479651167698867715842196138295672507499622992600707728757222192047989853797133802340687600865580735380801218065188377447521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17479651167698867715842196138295672507499622992600707728757222192047989853797133802340687600865580735380801218065188377447521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (17479651167698867715842196138295672507499622992600707728757222192047989853797133802340687600865580735380801218065188377447521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P00AtanP5 * (q11EdgeS002G020082P00AtanDown ^ 2)) = q11EdgeS002G020082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P00AtanDown ^ 2) 5 q11EdgeS002G020082P00AtanP5 q11EdgeS002G020082P00AtanP6 q11EdgeS002G020082P00AtanP5_exact hBridge19
def q11EdgeS002G020082P00AtanSeries : QI := ⟨((188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343 : Rat) / (45045 * 2 ^ 494)), ((188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G020082P00AtanShifted : QI := ⟨((188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343 : Rat) / (45045 * 2 ^ 494)), ((188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G020082P00AtanPositive : QI := ⟨((65426076617576606811395535776200547359580430888981055789876520181399634315729308722457038681740194275444800522466548057273020929371713954456474295358698883484259008563 : Rat) / (859165191650390625 * 2 ^ 494)), ((65426076617616625329992599852870657666206497801214637209124274102114596879270899448455563334499347869607695640862922956587420584612793185614520934108675279344703291341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G020082P00AtanValue : QI := ⟨((1637028245343 : Rat) / 1099511627776), ((1637028245345 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5cbcd8db925d820c : q11EdgeS002G020082P00AtanSeries.lo = N3.frac (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce33d7a083c123a0 : q11EdgeS002G020082P00AtanSeries.hi = N3.frac (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanSeries_exact : atser q11EdgeS002G020082P00AtanRatio = q11EdgeS002G020082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082P00AtanRatio q11EdgeS002G020082P00AtanDown q11EdgeS002G020082P00AtanUp q11EdgeS002G020082P00AtanH0 q11EdgeS002G020082P00AtanP6 q11EdgeS002G020082P00AtanSeries
    q11EdgeS002G020082P00AtanDown_exact q11EdgeS002G020082P00AtanUp_exact q11EdgeS002G020082P00AtanH0_exact q11EdgeS002G020082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P00AtanDown = N3.frac (22570667177) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G020082P00AtanUp = N3.frac (90282668709) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082P00AtanH0 = N3.frac (8513896787042083444945728469459573806876678668676102859578366990211200923359470677062053782429956786961795137348430293) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e1d2ff640f76665c
  have hBridge7 : q11EdgeS002G020082P00AtanP6 = N3.frac (17479651167698867715842196138295672507499622992600707728757222192047989853797133802340687600865580735380801218065188377447521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f65ecffdce1fbbcd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (22570667177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22570667177 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G020082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22570667177 : Int) * (8513896787042083444945728469459573806876678668676102859578366990211200923359470677062053782429956786961795137348430293 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (192164330759656511728531640111985649451280388113863772856961287885220232978621697382858464099300524953006971059548422426687592861 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanH0) = N3.frac (192164330759656511728531640111985649451280388113863772856961287885220232978621697382858464099300524953006971059548422426687592861) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22570667177 : Int) * (17479651167698867715842196138295672507499622992600707728757222192047989853797133802340687600865580735380801218065188377447521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (394527388876190556174024419290226288186163027018967307800430853931753555001927996729168163404467639893102972648545566757176649274718217 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanP6) = N3.frac (394527388876190556174024419290226288186163027018967307800430853931753555001927996729168163404467639893102972648545566757176649274718217) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (394527388876190556174024419290226288186163027018967307800430853931753555001927996729168163404467639893102972648545566757176649274718217 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (394527388876190556174024419290226288186163027018967307800430853931753555001927996729168163404467639893102972648545566757176649274718217 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanP6) / (13 : Rat)) = N3.frac (394527388876190556174024419290226288186163027018967307800430853931753555001927996729168163404467639893102972648545566757176649274718217) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((192164330759656511728531640111985649451280388113863772856961287885220232978621697382858464099300524953006971059548422426687592861 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (394527388876190556174024419290226288186163027018967307800430853931753555001927996729168163404467639893102972648545566757176649274718217 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanH0) - ((q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanP6) / (13 : Rat))) = N3.frac (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((192164330759656511728531640111985649451280388113863772856961287885220232978621697382858464099300524953006971059548422426687592861 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (394527388876190556174024419290226288186163027018967307800430853931753555001927996729168163404467639893102972648545566757176649274718217 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (188753842114756853293484762808078416869969211672656121267789631766406980263436970681222737085688491385071201721986580158154282574698395099609264215667153 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanH0) + ((q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanP6) / (13 : Rat))) = N3.frac (188753842114756853293484762808078416869969211672656121267789631766406980263436970681222737085688491385071201721986580158154282574698395099609264215667153) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((90282668709 : Int) * 274877906944 - (22570667177 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G020082P00AtanUp - q11EdgeS002G020082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((188753842114756853293484762808078416869969211672656121267789631766406980263436970681222737085688491385071201721986580158154282574698395099609264215667153 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanH0) + ((q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P00AtanUp - q11EdgeS002G020082P00AtanDown)) = N3.frac (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G020082P00AtanSeries.lo = N3.frac (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5cbcd8db925d820c
  have hBridge52 : q11EdgeS002G020082P00AtanSeries.hi = N3.frac (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce33d7a083c123a0
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanH0) - ((q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanP6) / (13 : Rat))) = q11EdgeS002G020082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanH0) + ((q11EdgeS002G020082P00AtanDown * q11EdgeS002G020082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P00AtanUp - q11EdgeS002G020082P00AtanDown)) = q11EdgeS002G020082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fab75b9074aaa141 : q11EdgeS002G020082P00AtanShifted.lo = N3.frac (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_701a828ddbaa980b : q11EdgeS002G020082P00AtanShifted.hi = N3.frac (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanShifted_exact : atanS q11EdgeS002G020082P00AtanReduced = q11EdgeS002G020082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082P00AtanReduced q11EdgeS002G020082P00AtanRatio q11EdgeS002G020082P00AtanIndex q11EdgeS002G020082P00AtanSeries q11EdgeS002G020082P00AtanShifted
    q11EdgeS002G020082P00AtanIndex_exact q11EdgeS002G020082P00AtanRatio_exact q11EdgeS002G020082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P00AtanSeries.lo = N3.frac (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5cbcd8db925d820c
  have hBridge5 : q11EdgeS002G020082P00AtanSeries.hi = N3.frac (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce33d7a083c123a0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G020082P00AtanSeries.lo) = N3.frac (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G020082P00AtanSeries.hi) = N3.frac (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G020082P00AtanShifted.lo = N3.frac (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fab75b9074aaa141
  have hBridge17 : q11EdgeS002G020082P00AtanShifted.hi = N3.frac (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_701a828ddbaa980b
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G020082P00AtanSeries.lo) = q11EdgeS002G020082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G020082P00AtanSeries.hi) = q11EdgeS002G020082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G020082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_82839551ac0638ee : q11EdgeS002G020082P00AtanPositive.lo = N3.frac (65426076617576606811395535776200547359580430888981055789876520181399634315729308722457038681740194275444800522466548057273020929371713954456474295358698883484259008563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54ee8141b47ca7f6 : q11EdgeS002G020082P00AtanPositive.hi = N3.frac (65426076617616625329992599852870657666206497801214637209124274102114596879270899448455563334499347869607695640862922956587420584612793185614520934108675279344703291341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G020082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P00AtanPositive_exact : atanP q11EdgeS002G020082P00AtanMagnitude = q11EdgeS002G020082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082P00AtanMagnitude q11EdgeS002G020082P00AtanReduced q11EdgeS002G020082P00AtanShifted q11EdgeS002G020082P00AtanPositive
    q11EdgeS002G020082P00AtanReduced_exact q11EdgeS002G020082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P00AtanMagnitude = N3.frac (2692515842339165986911) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (1 : Int) * 221086807675000000000 < (2692515842339165986911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2471429034664165986910 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082P00AtanShifted.lo = N3.frac (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fab75b9074aaa141
  have hBridge24 : q11EdgeS002G020082P00AtanShifted.hi = N3.frac (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_701a828ddbaa980b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (188753842116852242114982082000705251489253382184653546873687887256031282728850852072139089690887101041352896429870391216442555213739423331952364835156433 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65426076617576606811395535776200547359580430888981055789876520181399634315729308722457038681740194275444800522466548057273020929371713954456474295358698883484259008563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P00AtanShifted.hi) = N3.frac (65426076617576606811395535776200547359580430888981055789876520181399634315729308722457038681740194275444800522466548057273020929371713954456474295358698883484259008563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (188753842114754119218679850807524130880743530404478991158012390322963923277619223629086573724671158249698808761242120954553828153920767865429790418423343 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65426076617616625329992599852870657666206497801214637209124274102114596879270899448455563334499347869607695640862922956587420584612793185614520934108675279344703291341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P00AtanShifted.lo) = N3.frac (65426076617616625329992599852870657666206497801214637209124274102114596879270899448455563334499347869607695640862922956587420584612793185614520934108675279344703291341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082P00AtanPositive.lo = N3.frac (65426076617576606811395535776200547359580430888981055789876520181399634315729308722457038681740194275444800522466548057273020929371713954456474295358698883484259008563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82839551ac0638ee
  have hBridge46 : q11EdgeS002G020082P00AtanPositive.hi = N3.frac (65426076617616625329992599852870657666206497801214637209124274102114596879270899448455563334499347869607695640862922956587420584612793185614520934108675279344703291341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54ee8141b47ca7f6
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65426076617576606811395535776200547359580430888981055789876520181399634315729308722457038681740194275444800522466548057273020929371713954456474295358698883484259008563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65426076617576606811395535776200547359580430888981055789876520181399634315729308722457038681740194275444800522466548057273020929371713954456474295358698883484259008563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P00AtanShifted.hi) = q11EdgeS002G020082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65426076617616625329992599852870657666206497801214637209124274102114596879270899448455563334499347869607695640862922956587420584612793185614520934108675279344703291341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65426076617616625329992599852870657666206497801214637209124274102114596879270899448455563334499347869607695640862922956587420584612793185614520934108675279344703291341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P00AtanShifted.lo) = q11EdgeS002G020082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082P00AtanValue_exact : atanI q11EdgeS002G020082P00AtanArgument = q11EdgeS002G020082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082P00AtanArgument q11EdgeS002G020082P00AtanMagnitude q11EdgeS002G020082P00AtanPositive q11EdgeS002G020082P00AtanValue
    q11EdgeS002G020082P00AtanMagnitude_exact q11EdgeS002G020082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P00AtanArgument = N3.frac (2692515842339165986911) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (0 : Int) * 221086807675000000000 ≤ (2692515842339165986911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2692515842339165986911 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P00AtanPositive.lo = N3.frac (65426076617576606811395535776200547359580430888981055789876520181399634315729308722457038681740194275444800522466548057273020929371713954456474295358698883484259008563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_82839551ac0638ee
  have hBridge10 : q11EdgeS002G020082P00AtanPositive.hi = N3.frac (65426076617616625329992599852870657666206497801214637209124274102114596879270899448455563334499347869607695640862922956587420584612793185614520934108675279344703291341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54ee8141b47ca7f6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1637028245343 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65426076617576606811395535776200547359580430888981055789876520181399634315729308722457038681740194275444800522466548057273020929371713954456474295358698883484259008563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10639424807025064180452917627645858632908925449302579132916301102408101510539986677976735437211663952055881882409407824638255316866219913072859360411384978296052645888 rfl
  have hInt13 : (65426076617576606811395535776200547359580430888981055789876520181399634315729308722457038681740194275444800522466548057273020929371713954456474295358698883484259008563 : Int) * 1099511627776 < ((1637028245343 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33304063770782395214104597127364508942855325593304803832849550537068420356690120308998010941693022248223619402704267590463449078281761590558965945188615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G020082P00AtanPositive.lo) = N3.frac (1637028245343) 1099511627776 := root129_rdn_cert (1637028245343 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1637028245345 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65426076617616625329992599852870657666206497801214637209124274102114596879270899448455563334499347869607695640862922956587420584612793185614520934108675279344703291341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10696762753059655580022851876536800279783908614021406964344983421447830262333323620684127060352681480538788920019403739868786075288675701953018948906226466087675887615 rfl
  have hInt17 : (65426076617616625329992599852870657666206497801214637209124274102114596879270899448455563334499347869607695640862922956587420584612793185614520934108675279344703291341 : Int) * 1099511627776 ≤ (1637028245345 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33246725824747803814534662878473567295980342428585976001420868218028691604896783366290619318552004719740712365094271675232918319859305801678806356693773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G020082P00AtanPositive.hi) = N3.frac (1637028245345) 1099511627776 := root129_rup_cert (1637028245345 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082P00AtanValue.lo = N3.frac (1637028245343) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G020082P00AtanValue.hi = N3.frac (1637028245345) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1637028245343 : Int) * 1099511627776 = (1637028245343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082P00AtanPositive.lo) = q11EdgeS002G020082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1637028245345 : Int) * 1099511627776 = (1637028245345 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082P00AtanPositive.hi) = q11EdgeS002G020082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082P00 : EV := ⟨⟨((-266042406507 : Rat) / 1099511627776), ((-266042406503 : Rat) / 1099511627776)⟩, ⟨((210211421483 : Rat) / 274877906944), ((840845685933 : Rat) / 1099511627776)⟩, ⟨((1637028245343 : Rat) / 1099511627776), ((1637028245345 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G020082P00AtU_exact : edge q11EdgeS002G020082P00U q11EdgeS002G020082Y = q11EdgeS002G020082P00 := by
  refine q11Edge082_exact q11EdgeS002G020082P00U q11EdgeS002G020082Y q11EdgeS002G020082P00LogArgument q11EdgeS002G020082P00AtanArgument q11EdgeS002G020082P00LogValue q11EdgeS002G020082P00AtanValue q11EdgeS002G020082P00
    q11EdgeS002G020082P00LogArgument_exact q11EdgeS002G020082P00AtanArgument_exact q11EdgeS002G020082P00LogValue_exact q11EdgeS002G020082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P00U = N3.frac (2692515842339165986911) (1257456665819175445000) := rfl
  have hBridge5 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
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
  have hInt17 : 0 < (1257456665819175445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257456665819175444999 rfl
  have hInt18 : (0 : Int) * 1257456665819175445000 ≤ (2692515842339165986911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2692515842339165986911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082P00LogValue.lo = N3.frac (210211421483) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G020082P00LogValue.hi = N3.frac (840845685933) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (210211421483 : Int) * (274877906944 : Int) = (210211421483 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.lo) = N3.frac (210211421483) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (840845685933 : Int) * (1099511627776 : Int) = (840845685933 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.hi) = N3.frac (840845685933) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082P00AtanValue.lo = N3.frac (1637028245343) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G020082P00AtanValue.hi = N3.frac (1637028245345) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((210211421483 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64666485461 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.lo) - (1 : Rat)) = N3.frac (-64666485461) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345647056373155813501519790080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2692515842339165986911 : Int) * (-64666485461 : Int) * (345647056373155813501519790080000 : Int) = (-174115536572137845523445897800971 : Int) * 1257456665819175445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.lo) - (1 : Rat))) = N3.frac (-174115536572137845523445897800971) (345647056373155813501519790080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (1637028245343 : Int) * (4320588204664447668768997376 : Int) = (1131016715114657985648515625 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082P00AtanValue.lo) = N3.frac (1131016715114657985648515625) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345647056373155813501519790080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345647056373155813501519790080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-174115536572137845523445897800971 : Int) * 4320588204664447668768997376 + (1131016715114657985648515625 : Int) * 345647056373155813501519790080000) * (345647056373155813501519790080000 : Int) = (-83634199362965206671564647800971 : Int) * 345647056373155813501519790080000 * 4320588204664447668768997376 := rfl
  have hBridge57 : ((q11EdgeS002G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P00AtanValue.lo)) = N3.frac (-83634199362965206671564647800971) (345647056373155813501519790080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((840845685933 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-258665941843 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.hi) - (1 : Rat)) = N3.frac (-258665941843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2692515842339165986911 : Int) * (-258665941843 : Int) * (1382588225492623254006079160320000 : Int) = (-696462146285858866251444425216973 : Int) * 1257456665819175445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.hi) - (1 : Rat))) = N3.frac (-696462146285858866251444425216973) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (1637028245345 : Int) * (4320588204664447668768997376 : Int) = (1131016715116039778196484375 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082P00AtanValue.hi) = N3.frac (1131016715116039778196484375) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-696462146285858866251444425216973 : Int) * 4320588204664447668768997376 + (1131016715116039778196484375 : Int) * 1382588225492623254006079160320000) * (1382588225492623254006079160320000 : Int) = (-334536797448726137228569425216973 : Int) * 1382588225492623254006079160320000 * 4320588204664447668768997376 := rfl
  have hBridge77 : ((q11EdgeS002G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P00AtanValue.hi)) = N3.frac (-334536797448726137228569425216973) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345647056373155813501519790080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-266042406507 : Int) * 345647056373155813501519790080000 ≤ (-83634199362965206671564647800971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258687380517306138306902967189504 rfl
  have hInt80 : (-83634199362965206671564647800971 : Int) * 1099511627776 < ((-266042406507 : Int)+1) * 345647056373155813501519790080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86959675855849675194616822890495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P00AtanValue.lo))) = N3.frac (-266042406507) 1099511627776 := root129_rdn_cert (-266042406507 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1382588225492623254006079160320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-266042406503 : Int)-1) * 1382588225492623254006079160320000 < (-334536797448726137228569425216973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333612353787436364917741507837951 rfl
  have hInt84 : (-334536797448726137228569425216973 : Int) * 1099511627776 ≤ (-266042406503 : Int) * 1382588225492623254006079160320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1048975871705186889088337652482048 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P00AtanValue.hi))) = N3.frac (-266042406503) 1099511627776 := root129_rup_cert (-266042406503 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082P00.g.lo = N3.frac (-266042406507) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-266042406507 : Int) * 1099511627776 = (-266042406507 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P00AtanValue.lo))) = q11EdgeS002G020082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082P00.g.hi = N3.frac (-266042406503) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-266042406503 : Int) * 1099511627776 = (-266042406503 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P00AtanValue.hi))) = q11EdgeS002G020082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082P00.l.lo = N3.frac (210211421483) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (210211421483 : Int) * 274877906944 = (210211421483 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.lo) = q11EdgeS002G020082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082P00.l.hi = N3.frac (840845685933) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (840845685933 : Int) * 1099511627776 = (840845685933 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P00LogValue.hi) = q11EdgeS002G020082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082P00.a.lo = N3.frac (1637028245343) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1637028245343 : Int) * 1099511627776 = (1637028245343 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G020082P00AtanValue.lo = q11EdgeS002G020082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082P00.a.hi = N3.frac (1637028245345) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1637028245345 : Int) * 1099511627776 = (1637028245345 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G020082P00AtanValue.hi = q11EdgeS002G020082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082P00_exact : edge (q11EdgeS002G020082X - pinnedEdge 0) q11EdgeS002G020082Y = q11EdgeS002G020082P00 := by
  rw [q11EdgeS002G020082P00U_exact]
  exact q11EdgeS002G020082P00AtU_exact

end Li2Lean.P0.Q11Data
end
