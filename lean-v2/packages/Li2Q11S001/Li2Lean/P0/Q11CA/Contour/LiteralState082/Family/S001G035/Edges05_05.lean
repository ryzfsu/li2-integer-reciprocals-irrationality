/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G035.Coordinates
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
def q11EdgeS001G035082P05U : Rat := ((3819886215583844833477 : Rat) / 2508402052688407302500)
def q11EdgeS001G035082P05LogArgument : Rat := ((14701683711265659725137025428687785859909529 : Rat) / 6292080857931415284879474074135326506250000)
def q11EdgeS001G035082P05AtanArgument : Rat := ((3819886215583844833477 : Rat) / 331893072025000000000)
theorem q11EdgeS001G035082P05U_exact : q11EdgeS001G035082X - pinnedEdge 5 = q11EdgeS001G035082P05U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 32 - (28 : Int) * 5016804105376814605000) * (2508402052688407302500 : Int) = (3819886215583844833477 : Int) * 5016804105376814605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G035082X - pinnedEdge 5) = N3.frac (3819886215583844833477) (2508402052688407302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082P05U = N3.frac (3819886215583844833477) (2508402052688407302500) := rfl
  have hInt9 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3819886215583844833477 : Int) * 2508402052688407302500 = (3819886215583844833477 : Int) * 2508402052688407302500 := rfl
  have hBridge12 : (q11EdgeS001G035082X - pinnedEdge 5) = q11EdgeS001G035082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082P05LogArgument_exact : q11EdgeS001G035082P05U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082P05LogArgument := by
  have hBridge1 : q11EdgeS001G035082P05U = N3.frac (3819886215583844833477) (2508402052688407302500) := rfl
  have hInt2 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3819886215583844833477 : Int) * (3819886215583844833477 : Int) * (6292080857931415284879474074135326506250000 : Int) = (14591530700007467887536400428687785859909529 : Int) * 2508402052688407302500 * 2508402052688407302500 := rfl
  have hBridge6 : (q11EdgeS001G035082P05U * q11EdgeS001G035082P05U) = N3.frac (14591530700007467887536400428687785859909529) (6292080857931415284879474074135326506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05U ^ 2) = (q11EdgeS001G035082P05U * q11EdgeS001G035082P05U) := pow_two q11EdgeS001G035082P05U
  have hBridge8 : (q11EdgeS001G035082P05U ^ 2) = N3.frac (14591530700007467887536400428687785859909529) (6292080857931415284879474074135326506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt10 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132757228810000000 : Int) * (132757228810000000 : Int) * (1006732937269026445580715851861652241 : Int) = (17624481801310694016100000000000000 : Int) * 1003360821075362921 * 1003360821075362921 := rfl
  have hBridge14 : (q11EdgeS001G035082Y * q11EdgeS001G035082Y) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G035082Y ^ 2) = (q11EdgeS001G035082Y * q11EdgeS001G035082Y) := pow_two q11EdgeS001G035082Y
  have hBridge16 : (q11EdgeS001G035082Y ^ 2) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := hBridge15.trans hBridge14
  have hInt17 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14591530700007467887536400428687785859909529 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 6292080857931415284879474074135326506250000) * (6292080857931415284879474074135326506250000 : Int) = (14701683711265659725137025428687785859909529 : Int) * 6292080857931415284879474074135326506250000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082P05U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (14701683711265659725137025428687785859909529) (6292080857931415284879474074135326506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082P05LogArgument = N3.frac (14701683711265659725137025428687785859909529) (6292080857931415284879474074135326506250000) := rfl
  have hInt23 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14701683711265659725137025428687785859909529 : Int) * 6292080857931415284879474074135326506250000 = (14701683711265659725137025428687785859909529 : Int) * 6292080857931415284879474074135326506250000 := rfl
  have hBridge26 : ((q11EdgeS001G035082P05U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082P05AtanArgument_exact : q11EdgeS001G035082P05U / q11EdgeS001G035082Y = q11EdgeS001G035082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G035082P05U = N3.frac (3819886215583844833477) (2508402052688407302500) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (331893072025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3819886215583844833477 : Int) * 1003360821075362921 * (331893072025000000000 : Int) = (3819886215583844833477 : Int) * 2508402052688407302500 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082P05U / q11EdgeS001G035082Y) = N3.frac (3819886215583844833477) (331893072025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082P05AtanArgument = N3.frac (3819886215583844833477) (331893072025000000000) := rfl
  have hInt10 : (331893072025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (331893072025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3819886215583844833477 : Int) * 331893072025000000000 = (3819886215583844833477 : Int) * 331893072025000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082P05U / q11EdgeS001G035082Y) = q11EdgeS001G035082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082P05LogK : Int := 1
def q11EdgeS001G035082P05LogDown : Rat := ((160565643479 : Rat) / 137438953472)
def q11EdgeS001G035082P05LogUp : Rat := ((1284525147833 : Rat) / 1099511627776)
def q11EdgeS001G035082P05LogY : Rat := ((23126690007 : Rat) / 298004596951)
theorem q11EdgeS001G035082P05LogK_exact : logRed q11EdgeS001G035082P05LogArgument = q11EdgeS001G035082P05LogK := by
  have hBridge1 : q11EdgeS001G035082P05LogArgument = N3.frac (14701683711265659725137025428687785859909529) (6292080857931415284879474074135326506250000) := rfl
  have hInt2 : (6292080857931415284879474074135326506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-467519797141735567660184959528815098017431 : Int) * 14701683711265659725137025428687785859909529 + (1092377599958649441221322392237221878955348 : Int) * 6292080857931415284879474074135326506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082P05LogArgument.num = (14701683711265659725137025428687785859909529 : Int) ∧ q11EdgeS001G035082P05LogArgument.den = (6292080857931415284879474074135326506250000 : Nat) := N3.canonical hInt2 (-467519797141735567660184959528815098017431) (1092377599958649441221322392237221878955348) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14701683711265659725137025428687785859909529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14701683711265659725137025428687785859909529 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14701683711265659725137025428687785859909529 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6292080857931415284879474074135326506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6292080857931415284879474074135326506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6292080857931415284879474074135326506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12584161715862830569758948148270653012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14701683711265659725137025428687785859909529 : Int) * 1 * (12584161715862830569758948148270653012500000 : Int) = (14701683711265659725137025428687785859909529 : Int) * 6292080857931415284879474074135326506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082P05LogArgument / pow2z (1 : Int)) = N3.frac (14701683711265659725137025428687785859909529) (12584161715862830569758948148270653012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12584161715862830569758948148270653012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12584161715862830569758948148270653012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14701683711265659725137025428687785859909529 : Int) * 3 ≤ (4 : Int) * 12584161715862830569758948148270653012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6231595729654343103624716307019254470271413 rfl
  have hBridge42 : (q11EdgeS001G035082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12584161715862830569758948148270653012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12584161715862830569758948148270653012499999 rfl
  have hInt45 : (2 : Int) * 12584161715862830569758948148270653012500000 ≤ (14701683711265659725137025428687785859909529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18936727702071318035893179989522051554728587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G035082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G035082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14701683711265659725137025428687785859909529 : Int) - (Nat.log2 6292080857931415284879474074135326506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G035082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G035082P05LogDown_exact : rdn (q11EdgeS001G035082P05LogArgument / pow2z q11EdgeS001G035082P05LogK) = q11EdgeS001G035082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G035082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P05LogArgument = N3.frac (14701683711265659725137025428687785859909529) (6292080857931415284879474074135326506250000) := rfl
  have hInt10 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12584161715862830569758948148270653012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14701683711265659725137025428687785859909529 : Int) * 1 * (12584161715862830569758948148270653012500000 : Int) = (14701683711265659725137025428687785859909529 : Int) * 6292080857931415284879474074135326506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P05LogArgument / pow2z q11EdgeS001G035082P05LogK) = N3.frac (14701683711265659725137025428687785859909529) (12584161715862830569758948148270653012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12584161715862830569758948148270653012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1284525147832 : Int) * 12584161715862830569758948148270653012500000 ≤ (14701683711265659725137025428687785859909529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11113096502353914981028422489703486983477504 rfl
  have hInt18 : (14701683711265659725137025428687785859909529 : Int) * 1099511627776 < ((1284525147832 : Int)+1) * 12584161715862830569758948148270653012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1471065213508915588730525658567166029022495 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082P05LogArgument / pow2z q11EdgeS001G035082P05LogK)) = N3.frac (1284525147832) 1099511627776 := root129_rdn_cert (1284525147832 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P05LogDown = N3.frac (160565643479) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284525147832 : Int) * 137438953472 = (160565643479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082P05LogArgument / pow2z q11EdgeS001G035082P05LogK)) = q11EdgeS001G035082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P05LogUp_exact : rup (q11EdgeS001G035082P05LogArgument / pow2z q11EdgeS001G035082P05LogK) = q11EdgeS001G035082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G035082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P05LogArgument = N3.frac (14701683711265659725137025428687785859909529) (6292080857931415284879474074135326506250000) := rfl
  have hInt10 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12584161715862830569758948148270653012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14701683711265659725137025428687785859909529 : Int) * 1 * (12584161715862830569758948148270653012500000 : Int) = (14701683711265659725137025428687785859909529 : Int) * 6292080857931415284879474074135326506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P05LogArgument / pow2z q11EdgeS001G035082P05LogK) = N3.frac (14701683711265659725137025428687785859909529) (12584161715862830569758948148270653012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12584161715862830569758948148270653012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1284525147833 : Int)-1) * 12584161715862830569758948148270653012500000 < (14701683711265659725137025428687785859909529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11113096502353914981028422489703486983477503 rfl
  have hInt18 : (14701683711265659725137025428687785859909529 : Int) * 1099511627776 ≤ (1284525147833 : Int) * 12584161715862830569758948148270653012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1471065213508915588730525658567166029022496 rfl
  have hBridge19 : (rup (q11EdgeS001G035082P05LogArgument / pow2z q11EdgeS001G035082P05LogK)) = N3.frac (1284525147833) 1099511627776 := root129_rup_cert (1284525147833 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P05LogUp = N3.frac (1284525147833) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284525147833 : Int) * 1099511627776 = (1284525147833 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082P05LogArgument / pow2z q11EdgeS001G035082P05LogK)) = q11EdgeS001G035082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P05LogY_exact : logCoordinate q11EdgeS001G035082P05LogDown = q11EdgeS001G035082P05LogY := by
  have hBridge1 : q11EdgeS001G035082P05LogDown = N3.frac (160565643479) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((160565643479 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (23126690007 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082P05LogDown - (1 : Rat)) = N3.frac (23126690007) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((160565643479 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (298004596951 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082P05LogDown + (1 : Rat)) = N3.frac (298004596951) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23126690007 : Int) * 137438953472 * (298004596951 : Int) = (23126690007 : Int) * 137438953472 * (298004596951 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082P05LogDown - (1 : Rat)) / (q11EdgeS001G035082P05LogDown + (1 : Rat))) = N3.frac (23126690007) (298004596951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082P05LogDown = ((q11EdgeS001G035082P05LogDown - (1 : Rat)) / (q11EdgeS001G035082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082P05LogDown = N3.frac (23126690007) (298004596951) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt23 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23126690007 : Int) * 298004596951 = (23126690007 : Int) * 298004596951 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082P05LogDown = q11EdgeS001G035082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082P05LogH0 : Rat := ((2130907031642066793672230926643370641676714319619191036492599608016293705609829578889370931383609143398667738871065292 : Rat) / 2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385)
def q11EdgeS001G035082P05LogH1 : Rat := ((24033537823941467960808930031070036305183875111741496574496009086126368449798421615410886741729 : Rat) / 71839895491477227681696441753285264537186708183625321133542063356660558365798924920139346169155)
def q11EdgeS001G035082P05LogH2 : Rat := ((54162850888098901151956094064974105279429243206913652490468272045549152 : Rat) / 269648811378089119847806319889035284468720422546805957612509508472142385)
def q11EdgeS001G035082P05LogH3 : Rat := ((87161379282269895162118462882204689262241006615 : Rat) / 607271051664397306053990779954916757964206365677)
def q11EdgeS001G035082P05LogH4 : Rat := ((981687731959326406400852 : Rat) / 8791867240588867891143699)
def q11EdgeS001G035082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P05LogP1 : Rat := ((534843790679873660049 : Rat) / 88806739803927958496401)
def q11EdgeS001G035082P05LogP2 : Rat := ((286057880428816510585785685048423218682401 : Rat) / 7886637034602562416285594544869048804729952801)
def q11EdgeS001G035082P05LogP3 : Rat := ((152996281122398265889275422580443874492276426621747083173097649 : Rat) / 700386523059971739864431999711779959659014084537158331461063658369201)
def q11EdgeS001G035082P05LogP4 : Rat := ((81829110955427084038218422149568533042120966824118472134914942566933629238507124801 : Rat) / 62199043715564699291512070782065164101460353405736208773629492083688795121903831099687745601)
def q11EdgeS001G035082P05LogP5 : Rat := ((43765791891364599859471180675302246741113136200182361042163228508485551866659758243816435497219490775249 : Rat) / 5523694291301294722277126403051764998533552971060832851970101083185218576470938381237762200743452559351509362082001)
def q11EdgeS001G035082P05LogP6 : Rat := ((23407862037283919978797930371724435705885196535285203143749949077100323895152291141228120279028387431699753709778530089327201 : Rat) / 490541281684036325727416648878508238460482848611925367754357079549255124188097219667838470456539359315287793295056078995853291330825378401)
theorem q11EdgeS001G035082P05LogH6_exact : hsum (q11EdgeS001G035082P05LogY ^ 2) 6 0 = q11EdgeS001G035082P05LogH6 := by
  have hBridge1 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt2 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge6 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge8 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082P05LogH5_exact : hsum (q11EdgeS001G035082P05LogY ^ 2) 5 1 = q11EdgeS001G035082P05LogH5 := by
  have hBridge1 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt2 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge6 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge8 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (534843790679873660049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 88806739803927958496401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH6)) = q11EdgeS001G035082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P05LogY ^ 2) 5 0 q11EdgeS001G035082P05LogH6 q11EdgeS001G035082P05LogH5 q11EdgeS001G035082P05LogH6_exact hBridge32
theorem q11EdgeS001G035082P05LogH4_exact : hsum (q11EdgeS001G035082P05LogY ^ 2) 4 2 = q11EdgeS001G035082P05LogH4 := by
  have hBridge1 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt2 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge6 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge8 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P05LogH4 = N3.frac (981687731959326406400852) (8791867240588867891143699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (976874137843207543460411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (534843790679873660049 : Int) * (1 : Int) * (976874137843207543460411 : Int) = (534843790679873660049 : Int) * 88806739803927958496401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH5) = N3.frac (534843790679873660049) (976874137843207543460411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (976874137843207543460411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8791867240588867891143699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 976874137843207543460411 + (534843790679873660049 : Int) * 9) * (8791867240588867891143699 : Int) = (981687731959326406400852 : Int) * 9 * 976874137843207543460411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH5)) = N3.frac (981687731959326406400852) (8791867240588867891143699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8791867240588867891143699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8791867240588867891143699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (981687731959326406400852 : Int) * 8791867240588867891143699 = (981687731959326406400852 : Int) * 8791867240588867891143699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH5)) = q11EdgeS001G035082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P05LogY ^ 2) 4 1 q11EdgeS001G035082P05LogH5 q11EdgeS001G035082P05LogH4 q11EdgeS001G035082P05LogH5_exact hBridge32
theorem q11EdgeS001G035082P05LogH3_exact : hsum (q11EdgeS001G035082P05LogY ^ 2) 3 3 = q11EdgeS001G035082P05LogH3 := by
  have hBridge1 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt2 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge6 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge8 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P05LogH3 = N3.frac (87161379282269895162118462882204689262241006615) (607271051664397306053990779954916757964206365677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P05LogH4 = N3.frac (981687731959326406400852) (8791867240588867891143699) := rfl
  have hInt19 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8791867240588867891143699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86753007380628186579141539993559536852029480811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (534843790679873660049 : Int) * (981687731959326406400852 : Int) * (86753007380628186579141539993559536852029480811 : Int) = (58338843091672654710988984092164630030217972 : Int) * 88806739803927958496401 * 8791867240588867891143699 := rfl
  have hBridge23 : ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH4) = N3.frac (58338843091672654710988984092164630030217972) (86753007380628186579141539993559536852029480811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86753007380628186579141539993559536852029480811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (607271051664397306053990779954916757964206365677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86753007380628186579141539993559536852029480811 + (58338843091672654710988984092164630030217972 : Int) * 7) * (607271051664397306053990779954916757964206365677 : Int) = (87161379282269895162118462882204689262241006615 : Int) * 7 * 86753007380628186579141539993559536852029480811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH4)) = N3.frac (87161379282269895162118462882204689262241006615) (607271051664397306053990779954916757964206365677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (607271051664397306053990779954916757964206365677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (607271051664397306053990779954916757964206365677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87161379282269895162118462882204689262241006615 : Int) * 607271051664397306053990779954916757964206365677 = (87161379282269895162118462882204689262241006615 : Int) * 607271051664397306053990779954916757964206365677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH4)) = q11EdgeS001G035082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P05LogY ^ 2) 3 2 q11EdgeS001G035082P05LogH4 q11EdgeS001G035082P05LogH3 q11EdgeS001G035082P05LogH4_exact hBridge32
theorem q11EdgeS001G035082P05LogH2_exact : hsum (q11EdgeS001G035082P05LogY ^ 2) 2 4 = q11EdgeS001G035082P05LogH2 := by
  have hBridge1 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt2 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge6 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge8 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P05LogH2 = N3.frac (54162850888098901151956094064974105279429243206913652490468272045549152) (269648811378089119847806319889035284468720422546805957612509508472142385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P05LogH3 = N3.frac (87161379282269895162118462882204689262241006615) (607271051664397306053990779954916757964206365677) := rfl
  have hInt19 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (607271051664397306053990779954916757964206365677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53929762275617823969561263977807056893744084509361191522501901694428477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (534843790679873660049 : Int) * (87161379282269895162118462882204689262241006615 : Int) * (53929762275617823969561263977807056893744084509361191522501901694428477 : Int) = (46617722496215436478966017433409677137031739510492193593274070224135 : Int) * 88806739803927958496401 * 607271051664397306053990779954916757964206365677 := rfl
  have hBridge23 : ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH3) = N3.frac (46617722496215436478966017433409677137031739510492193593274070224135) (53929762275617823969561263977807056893744084509361191522501901694428477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53929762275617823969561263977807056893744084509361191522501901694428477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (269648811378089119847806319889035284468720422546805957612509508472142385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53929762275617823969561263977807056893744084509361191522501901694428477 + (46617722496215436478966017433409677137031739510492193593274070224135 : Int) * 5) * (269648811378089119847806319889035284468720422546805957612509508472142385 : Int) = (54162850888098901151956094064974105279429243206913652490468272045549152 : Int) * 5 * 53929762275617823969561263977807056893744084509361191522501901694428477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH3)) = N3.frac (54162850888098901151956094064974105279429243206913652490468272045549152) (269648811378089119847806319889035284468720422546805957612509508472142385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (269648811378089119847806319889035284468720422546805957612509508472142385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (269648811378089119847806319889035284468720422546805957612509508472142385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54162850888098901151956094064974105279429243206913652490468272045549152 : Int) * 269648811378089119847806319889035284468720422546805957612509508472142385 = (54162850888098901151956094064974105279429243206913652490468272045549152 : Int) * 269648811378089119847806319889035284468720422546805957612509508472142385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH3)) = q11EdgeS001G035082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P05LogY ^ 2) 2 3 q11EdgeS001G035082P05LogH3 q11EdgeS001G035082P05LogH2 q11EdgeS001G035082P05LogH3_exact hBridge32
theorem q11EdgeS001G035082P05LogH1_exact : hsum (q11EdgeS001G035082P05LogY ^ 2) 1 5 = q11EdgeS001G035082P05LogH1 := by
  have hBridge1 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt2 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge6 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge8 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P05LogH1 = N3.frac (24033537823941467960808930031070036305183875111741496574496009086126368449798421615410886741729) (71839895491477227681696441753285264537186708183625321133542063356660558365798924920139346169155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P05LogH2 = N3.frac (54162850888098901151956094064974105279429243206913652490468272045549152) (269648811378089119847806319889035284468720422546805957612509508472142385) := rfl
  have hInt19 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (269648811378089119847806319889035284468720422546805957612509508472142385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23946631830492409227232147251095088179062236061208440377847354452220186121932974973379782056385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (534843790679873660049 : Int) * (54162850888098901151956094064974105279429243206913652490468272045549152 : Int) * (23946631830492409227232147251095088179062236061208440377847354452220186121932974973379782056385 : Int) = (28968664483019577858927593324982708707213016844352065549551544635394109288482214010368228448 : Int) * 88806739803927958496401 * 269648811378089119847806319889035284468720422546805957612509508472142385 := rfl
  have hBridge23 : ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH2) = N3.frac (28968664483019577858927593324982708707213016844352065549551544635394109288482214010368228448) (23946631830492409227232147251095088179062236061208440377847354452220186121932974973379782056385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23946631830492409227232147251095088179062236061208440377847354452220186121932974973379782056385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71839895491477227681696441753285264537186708183625321133542063356660558365798924920139346169155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23946631830492409227232147251095088179062236061208440377847354452220186121932974973379782056385 + (28968664483019577858927593324982708707213016844352065549551544635394109288482214010368228448 : Int) * 3) * (71839895491477227681696441753285264537186708183625321133542063356660558365798924920139346169155 : Int) = (24033537823941467960808930031070036305183875111741496574496009086126368449798421615410886741729 : Int) * 3 * 23946631830492409227232147251095088179062236061208440377847354452220186121932974973379782056385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH2)) = N3.frac (24033537823941467960808930031070036305183875111741496574496009086126368449798421615410886741729) (71839895491477227681696441753285264537186708183625321133542063356660558365798924920139346169155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71839895491477227681696441753285264537186708183625321133542063356660558365798924920139346169155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71839895491477227681696441753285264537186708183625321133542063356660558365798924920139346169155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24033537823941467960808930031070036305183875111741496574496009086126368449798421615410886741729 : Int) * 71839895491477227681696441753285264537186708183625321133542063356660558365798924920139346169155 = (24033537823941467960808930031070036305183875111741496574496009086126368449798421615410886741729 : Int) * 71839895491477227681696441753285264537186708183625321133542063356660558365798924920139346169155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH2)) = q11EdgeS001G035082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P05LogY ^ 2) 1 4 q11EdgeS001G035082P05LogH2 q11EdgeS001G035082P05LogH1 q11EdgeS001G035082P05LogH2_exact hBridge32
theorem q11EdgeS001G035082P05LogH0_exact : hsum (q11EdgeS001G035082P05LogY ^ 2) 0 6 = q11EdgeS001G035082P05LogH0 := by
  have hBridge1 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt2 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge6 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge8 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P05LogH0 = N3.frac (2130907031642066793672230926643370641676714319619191036492599608016293705609829578889370931383609143398667738871065292) (2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P05LogH1 = N3.frac (24033537823941467960808930031070036305183875111741496574496009086126368449798421615410886741729) (71839895491477227681696441753285264537186708183625321133542063356660558365798924920139346169155) := rfl
  have hInt19 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71839895491477227681696441753285264537186708183625321133542063356660558365798924920139346169155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (534843790679873660049 : Int) * (24033537823941467960808930031070036305183875111741496574496009086126368449798421615410886741729 : Int) * (2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 : Int) = (4284729491068325595537261468441117241296425760770388484110690989984553668518302112832484097379908048336634469494907 : Int) * 88806739803927958496401 * 71839895491477227681696441753285264537186708183625321133542063356660558365798924920139346169155 := rfl
  have hBridge23 : ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH1) = N3.frac (4284729491068325595537261468441117241296425760770388484110690989984553668518302112832484097379908048336634469494907) (2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 + (4284729491068325595537261468441117241296425760770388484110690989984553668518302112832484097379908048336634469494907 : Int) * 1) * (2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 : Int) = (2130907031642066793672230926643370641676714319619191036492599608016293705609829578889370931383609143398667738871065292 : Int) * 1 * 2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH1)) = N3.frac (2130907031642066793672230926643370641676714319619191036492599608016293705609829578889370931383609143398667738871065292) (2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2130907031642066793672230926643370641676714319619191036492599608016293705609829578889370931383609143398667738871065292 : Int) * 2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 = (2130907031642066793672230926643370641676714319619191036492599608016293705609829578889370931383609143398667738871065292 : Int) * 2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P05LogY ^ 2) * q11EdgeS001G035082P05LogH1)) = q11EdgeS001G035082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P05LogY ^ 2) 0 5 q11EdgeS001G035082P05LogH1 q11EdgeS001G035082P05LogH0 q11EdgeS001G035082P05LogH1_exact hBridge32
theorem q11EdgeS001G035082P05LogP0_exact : (q11EdgeS001G035082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P05LogP0 := by
  have hBridge1 : q11EdgeS001G035082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082P05LogP1_exact : (q11EdgeS001G035082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P05LogP1 := by
  have hBridge1 : q11EdgeS001G035082P05LogP1 = N3.frac (534843790679873660049) (88806739803927958496401) := rfl
  have hBridge2 : q11EdgeS001G035082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt4 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge8 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge10 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (534843790679873660049 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 1 * 88806739803927958496401 := rfl
  have hBridge15 : (q11EdgeS001G035082P05LogP0 * (q11EdgeS001G035082P05LogY ^ 2)) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (534843790679873660049 : Int) * 88806739803927958496401 = (534843790679873660049 : Int) * 88806739803927958496401 := rfl
  have hBridge19 : (q11EdgeS001G035082P05LogP0 * (q11EdgeS001G035082P05LogY ^ 2)) = q11EdgeS001G035082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P05LogY ^ 2) 0 q11EdgeS001G035082P05LogP0 q11EdgeS001G035082P05LogP1 q11EdgeS001G035082P05LogP0_exact hBridge19
theorem q11EdgeS001G035082P05LogP2_exact : (q11EdgeS001G035082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P05LogP2 := by
  have hBridge1 : q11EdgeS001G035082P05LogP2 = N3.frac (286057880428816510585785685048423218682401) (7886637034602562416285594544869048804729952801) := rfl
  have hBridge2 : q11EdgeS001G035082P05LogP1 = N3.frac (534843790679873660049) (88806739803927958496401) := rfl
  have hBridge3 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt4 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge8 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge10 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge9.trans hBridge8
  have hInt11 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7886637034602562416285594544869048804729952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (534843790679873660049 : Int) * (534843790679873660049 : Int) * (7886637034602562416285594544869048804729952801 : Int) = (286057880428816510585785685048423218682401 : Int) * 88806739803927958496401 * 88806739803927958496401 := rfl
  have hBridge15 : (q11EdgeS001G035082P05LogP1 * (q11EdgeS001G035082P05LogY ^ 2)) = N3.frac (286057880428816510585785685048423218682401) (7886637034602562416285594544869048804729952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7886637034602562416285594544869048804729952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7886637034602562416285594544869048804729952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (286057880428816510585785685048423218682401 : Int) * 7886637034602562416285594544869048804729952801 = (286057880428816510585785685048423218682401 : Int) * 7886637034602562416285594544869048804729952801 := rfl
  have hBridge19 : (q11EdgeS001G035082P05LogP1 * (q11EdgeS001G035082P05LogY ^ 2)) = q11EdgeS001G035082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P05LogY ^ 2) 1 q11EdgeS001G035082P05LogP1 q11EdgeS001G035082P05LogP2 q11EdgeS001G035082P05LogP1_exact hBridge19
theorem q11EdgeS001G035082P05LogP3_exact : (q11EdgeS001G035082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P05LogP3 := by
  have hBridge1 : q11EdgeS001G035082P05LogP3 = N3.frac (152996281122398265889275422580443874492276426621747083173097649) (700386523059971739864431999711779959659014084537158331461063658369201) := rfl
  have hBridge2 : q11EdgeS001G035082P05LogP2 = N3.frac (286057880428816510585785685048423218682401) (7886637034602562416285594544869048804729952801) := rfl
  have hBridge3 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt4 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge8 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge10 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge9.trans hBridge8
  have hInt11 : (7886637034602562416285594544869048804729952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (700386523059971739864431999711779959659014084537158331461063658369201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (286057880428816510585785685048423218682401 : Int) * (534843790679873660049 : Int) * (700386523059971739864431999711779959659014084537158331461063658369201 : Int) = (152996281122398265889275422580443874492276426621747083173097649 : Int) * 7886637034602562416285594544869048804729952801 * 88806739803927958496401 := rfl
  have hBridge15 : (q11EdgeS001G035082P05LogP2 * (q11EdgeS001G035082P05LogY ^ 2)) = N3.frac (152996281122398265889275422580443874492276426621747083173097649) (700386523059971739864431999711779959659014084537158331461063658369201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (700386523059971739864431999711779959659014084537158331461063658369201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (700386523059971739864431999711779959659014084537158331461063658369201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152996281122398265889275422580443874492276426621747083173097649 : Int) * 700386523059971739864431999711779959659014084537158331461063658369201 = (152996281122398265889275422580443874492276426621747083173097649 : Int) * 700386523059971739864431999711779959659014084537158331461063658369201 := rfl
  have hBridge19 : (q11EdgeS001G035082P05LogP2 * (q11EdgeS001G035082P05LogY ^ 2)) = q11EdgeS001G035082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P05LogY ^ 2) 2 q11EdgeS001G035082P05LogP2 q11EdgeS001G035082P05LogP3 q11EdgeS001G035082P05LogP2_exact hBridge19
theorem q11EdgeS001G035082P05LogP4_exact : (q11EdgeS001G035082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P05LogP4 := by
  have hBridge1 : q11EdgeS001G035082P05LogP4 = N3.frac (81829110955427084038218422149568533042120966824118472134914942566933629238507124801) (62199043715564699291512070782065164101460353405736208773629492083688795121903831099687745601) := rfl
  have hBridge2 : q11EdgeS001G035082P05LogP3 = N3.frac (152996281122398265889275422580443874492276426621747083173097649) (700386523059971739864431999711779959659014084537158331461063658369201) := rfl
  have hBridge3 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt4 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge8 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge10 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge9.trans hBridge8
  have hInt11 : (700386523059971739864431999711779959659014084537158331461063658369201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62199043715564699291512070782065164101460353405736208773629492083688795121903831099687745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152996281122398265889275422580443874492276426621747083173097649 : Int) * (534843790679873660049 : Int) * (62199043715564699291512070782065164101460353405736208773629492083688795121903831099687745601 : Int) = (81829110955427084038218422149568533042120966824118472134914942566933629238507124801 : Int) * 700386523059971739864431999711779959659014084537158331461063658369201 * 88806739803927958496401 := rfl
  have hBridge15 : (q11EdgeS001G035082P05LogP3 * (q11EdgeS001G035082P05LogY ^ 2)) = N3.frac (81829110955427084038218422149568533042120966824118472134914942566933629238507124801) (62199043715564699291512070782065164101460353405736208773629492083688795121903831099687745601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62199043715564699291512070782065164101460353405736208773629492083688795121903831099687745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62199043715564699291512070782065164101460353405736208773629492083688795121903831099687745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81829110955427084038218422149568533042120966824118472134914942566933629238507124801 : Int) * 62199043715564699291512070782065164101460353405736208773629492083688795121903831099687745601 = (81829110955427084038218422149568533042120966824118472134914942566933629238507124801 : Int) * 62199043715564699291512070782065164101460353405736208773629492083688795121903831099687745601 := rfl
  have hBridge19 : (q11EdgeS001G035082P05LogP3 * (q11EdgeS001G035082P05LogY ^ 2)) = q11EdgeS001G035082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P05LogY ^ 2) 3 q11EdgeS001G035082P05LogP3 q11EdgeS001G035082P05LogP4 q11EdgeS001G035082P05LogP3_exact hBridge19
theorem q11EdgeS001G035082P05LogP5_exact : (q11EdgeS001G035082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P05LogP5 := by
  have hBridge1 : q11EdgeS001G035082P05LogP5 = N3.frac (43765791891364599859471180675302246741113136200182361042163228508485551866659758243816435497219490775249) (5523694291301294722277126403051764998533552971060832851970101083185218576470938381237762200743452559351509362082001) := rfl
  have hBridge2 : q11EdgeS001G035082P05LogP4 = N3.frac (81829110955427084038218422149568533042120966824118472134914942566933629238507124801) (62199043715564699291512070782065164101460353405736208773629492083688795121903831099687745601) := rfl
  have hBridge3 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt4 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge8 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge10 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge9.trans hBridge8
  have hInt11 : (62199043715564699291512070782065164101460353405736208773629492083688795121903831099687745601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5523694291301294722277126403051764998533552971060832851970101083185218576470938381237762200743452559351509362082001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81829110955427084038218422149568533042120966824118472134914942566933629238507124801 : Int) * (534843790679873660049 : Int) * (5523694291301294722277126403051764998533552971060832851970101083185218576470938381237762200743452559351509362082001 : Int) = (43765791891364599859471180675302246741113136200182361042163228508485551866659758243816435497219490775249 : Int) * 62199043715564699291512070782065164101460353405736208773629492083688795121903831099687745601 * 88806739803927958496401 := rfl
  have hBridge15 : (q11EdgeS001G035082P05LogP4 * (q11EdgeS001G035082P05LogY ^ 2)) = N3.frac (43765791891364599859471180675302246741113136200182361042163228508485551866659758243816435497219490775249) (5523694291301294722277126403051764998533552971060832851970101083185218576470938381237762200743452559351509362082001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5523694291301294722277126403051764998533552971060832851970101083185218576470938381237762200743452559351509362082001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5523694291301294722277126403051764998533552971060832851970101083185218576470938381237762200743452559351509362082001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43765791891364599859471180675302246741113136200182361042163228508485551866659758243816435497219490775249 : Int) * 5523694291301294722277126403051764998533552971060832851970101083185218576470938381237762200743452559351509362082001 = (43765791891364599859471180675302246741113136200182361042163228508485551866659758243816435497219490775249 : Int) * 5523694291301294722277126403051764998533552971060832851970101083185218576470938381237762200743452559351509362082001 := rfl
  have hBridge19 : (q11EdgeS001G035082P05LogP4 * (q11EdgeS001G035082P05LogY ^ 2)) = q11EdgeS001G035082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P05LogY ^ 2) 4 q11EdgeS001G035082P05LogP4 q11EdgeS001G035082P05LogP5 q11EdgeS001G035082P05LogP4_exact hBridge19
theorem q11EdgeS001G035082P05LogP6_exact : (q11EdgeS001G035082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P05LogP6 := by
  have hBridge1 : q11EdgeS001G035082P05LogP6 = N3.frac (23407862037283919978797930371724435705885196535285203143749949077100323895152291141228120279028387431699753709778530089327201) (490541281684036325727416648878508238460482848611925367754357079549255124188097219667838470456539359315287793295056078995853291330825378401) := rfl
  have hBridge2 : q11EdgeS001G035082P05LogP5 = N3.frac (43765791891364599859471180675302246741113136200182361042163228508485551866659758243816435497219490775249) (5523694291301294722277126403051764998533552971060832851970101083185218576470938381237762200743452559351509362082001) := rfl
  have hBridge3 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hInt4 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge8 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge10 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge9.trans hBridge8
  have hInt11 : (5523694291301294722277126403051764998533552971060832851970101083185218576470938381237762200743452559351509362082001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (490541281684036325727416648878508238460482848611925367754357079549255124188097219667838470456539359315287793295056078995853291330825378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43765791891364599859471180675302246741113136200182361042163228508485551866659758243816435497219490775249 : Int) * (534843790679873660049 : Int) * (490541281684036325727416648878508238460482848611925367754357079549255124188097219667838470456539359315287793295056078995853291330825378401 : Int) = (23407862037283919978797930371724435705885196535285203143749949077100323895152291141228120279028387431699753709778530089327201 : Int) * 5523694291301294722277126403051764998533552971060832851970101083185218576470938381237762200743452559351509362082001 * 88806739803927958496401 := rfl
  have hBridge15 : (q11EdgeS001G035082P05LogP5 * (q11EdgeS001G035082P05LogY ^ 2)) = N3.frac (23407862037283919978797930371724435705885196535285203143749949077100323895152291141228120279028387431699753709778530089327201) (490541281684036325727416648878508238460482848611925367754357079549255124188097219667838470456539359315287793295056078995853291330825378401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (490541281684036325727416648878508238460482848611925367754357079549255124188097219667838470456539359315287793295056078995853291330825378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (490541281684036325727416648878508238460482848611925367754357079549255124188097219667838470456539359315287793295056078995853291330825378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23407862037283919978797930371724435705885196535285203143749949077100323895152291141228120279028387431699753709778530089327201 : Int) * 490541281684036325727416648878508238460482848611925367754357079549255124188097219667838470456539359315287793295056078995853291330825378401 = (23407862037283919978797930371724435705885196535285203143749949077100323895152291141228120279028387431699753709778530089327201 : Int) * 490541281684036325727416648878508238460482848611925367754357079549255124188097219667838470456539359315287793295056078995853291330825378401 := rfl
  have hBridge19 : (q11EdgeS001G035082P05LogP5 * (q11EdgeS001G035082P05LogY ^ 2)) = q11EdgeS001G035082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P05LogY ^ 2) 5 q11EdgeS001G035082P05LogP5 q11EdgeS001G035082P05LogP6 q11EdgeS001G035082P05LogP5_exact hBridge19
def q11EdgeS001G035082P05LogPositive : QI := ⟨((233280685343 : Rat) / 274877906944), ((466561370687 : Rat) / 549755813888)⟩
theorem q11EdgeS001G035082P05LogPositive_exact : logPos q11EdgeS001G035082P05LogArgument q11EdgeS001G035082P05LogK = q11EdgeS001G035082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082P05LogArgument q11EdgeS001G035082P05LogK q11EdgeS001G035082P05LogDown q11EdgeS001G035082P05LogUp q11EdgeS001G035082P05LogY q11EdgeS001G035082P05LogH0 q11EdgeS001G035082P05LogP6 q11EdgeS001G035082P05LogPositive
    q11EdgeS001G035082P05LogDown_exact q11EdgeS001G035082P05LogUp_exact q11EdgeS001G035082P05LogY_exact q11EdgeS001G035082P05LogH0_exact q11EdgeS001G035082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P05LogDown = N3.frac (160565643479) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G035082P05LogUp = N3.frac (1284525147833) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082P05LogY = N3.frac (23126690007) (298004596951) := rfl
  have hBridge7 : q11EdgeS001G035082P05LogH0 = N3.frac (2130907031642066793672230926643370641676714319619191036492599608016293705609829578889370931383609143398667738871065292) (2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385) := rfl
  have hBridge8 : q11EdgeS001G035082P05LogP6 = N3.frac (23407862037283919978797930371724435705885196535285203143749949077100323895152291141228120279028387431699753709778530089327201) (490541281684036325727416648878508238460482848611925367754357079549255124188097219667838470456539359315287793295056078995853291330825378401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (160565643479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160565643478 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (298004596951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298004596950 rfl
  have hInt15 : (0 : Int) * 298004596951 ≤ (23126690007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23126690007 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G035082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23126690007 : Int) * (2130907031642066793672230926643370641676714319619191036492599608016293705609829578889370931383609143398667738871065292 : Int) * (633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135 : Int) = (49280826354522618918046113804599589871662046780130949389077375684162536734703845563073832877345596260231799213662751149940937044 : Int) * 298004596951 * 2126622302150998468076693665174929524435417893858420648008488917026309151941311276776538447286229235350331104401570385 := rfl
  have hBridge21 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogH0) = N3.frac (49280826354522618918046113804599589871662046780130949389077375684162536734703845563073832877345596260231799213662751149940937044) (633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (49280826354522618918046113804599589871662046780130949389077375684162536734703845563073832877345596260231799213662751149940937044 : Int) * (633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135 : Int) = (98561652709045237836092227609199179743324093560261898778154751368325073469407691126147665754691192520463598427325502299881874088 : Int) * 1 * 633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogH0)) = N3.frac (98561652709045237836092227609199179743324093560261898778154751368325073469407691126147665754691192520463598427325502299881874088) (633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (490541281684036325727416648878508238460482848611925367754357079549255124188097219667838470456539359315287793295056078995853291330825378401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (146183556936078203779241750339486933768549188041445169029729633465209218035945363058717913485773332735020106173463387042101676883369399292552065855351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23126690007 : Int) * (23407862037283919978797930371724435705885196535285203143749949077100323895152291141228120279028387431699753709778530089327201 : Int) * (146183556936078203779241750339486933768549188041445169029729633465209218035945363058717913485773332735020106173463387042101676883369399292552065855351 : Int) = (541346369062888693595453748200041302597009165801811330439526931828134933162481807278994994964399859286015089144296309999992196719980407 : Int) * 298004596951 * 490541281684036325727416648878508238460482848611925367754357079549255124188097219667838470456539359315287793295056078995853291330825378401 := rfl
  have hBridge31 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogP6) = N3.frac (541346369062888693595453748200041302597009165801811330439526931828134933162481807278994994964399859286015089144296309999992196719980407) (146183556936078203779241750339486933768549188041445169029729633465209218035945363058717913485773332735020106173463387042101676883369399292552065855351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (298004596951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (23126690007 : Int) * (23126690007 : Int) * (88806739803927958496401 : Int) = (534843790679873660049 : Int) * 298004596951 * 298004596951 := rfl
  have hBridge36 : (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) = N3.frac (534843790679873660049) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G035082P05LogY ^ 2) = (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogY) := pow_two q11EdgeS001G035082P05LogY
  have hBridge38 : (q11EdgeS001G035082P05LogY ^ 2) = N3.frac (534843790679873660049) (88806739803927958496401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 88806739803927958496401 - (534843790679873660049 : Int) * 1) * (88806739803927958496401 : Int) = (88271896013248084836352 : Int) * 1 * 88806739803927958496401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G035082P05LogY ^ 2)) = N3.frac (88271896013248084836352) (88806739803927958496401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (146183556936078203779241750339486933768549188041445169029729633465209218035945363058717913485773332735020106173463387042101676883369399292552065855351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88806739803927958496401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (145303157904435100568710097541328587633060556368297289709570322314947846664212743392035599459017476960442203835047138279595640454052954136776122826752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (88271896013248084836352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (541346369062888693595453748200041302597009165801811330439526931828134933162481807278994994964399859286015089144296309999992196719980407 : Int) * 88806739803927958496401 * (145303157904435100568710097541328587633060556368297289709570322314947846664212743392035599459017476960442203835047138279595640454052954136776122826752 : Int) = (541346369062888693595453748200041302597009165801811330439526931828134933162481807278994994964399859286015089144296309999992196719980407 : Int) * 146183556936078203779241750339486933768549188041445169029729633465209218035945363058717913485773332735020106173463387042101676883369399292552065855351 * (88271896013248084836352 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogP6) / ((1 : Rat) - (q11EdgeS001G035082P05LogY ^ 2))) = N3.frac (541346369062888693595453748200041302597009165801811330439526931828134933162481807278994994964399859286015089144296309999992196719980407) (145303157904435100568710097541328587633060556368297289709570322314947846664212743392035599459017476960442203835047138279595640454052954136776122826752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (145303157904435100568710097541328587633060556368297289709570322314947846664212743392035599459017476960442203835047138279595640454052954136776122826752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (72651578952217550284355048770664293816530278184148644854785161157473923332106371696017799729508738480221101917523569139797820227026477068388061413376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (541346369062888693595453748200041302597009165801811330439526931828134933162481807278994994964399859286015089144296309999992196719980407 : Int) * (72651578952217550284355048770664293816530278184148644854785161157473923332106371696017799729508738480221101917523569139797820227026477068388061413376 : Int) = (541346369062888693595453748200041302597009165801811330439526931828134933162481807278994994964399859286015089144296309999992196719980407 : Int) * 1 * 145303157904435100568710097541328587633060556368297289709570322314947846664212743392035599459017476960442203835047138279595640454052954136776122826752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogP6) / ((1 : Rat) - (q11EdgeS001G035082P05LogY ^ 2)))) = N3.frac (541346369062888693595453748200041302597009165801811330439526931828134933162481807278994994964399859286015089144296309999992196719980407) (72651578952217550284355048770664293816530278184148644854785161157473923332106371696017799729508738480221101917523569139797820227026477068388061413376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G035082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G035082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G035082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G035082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1284525147833 : Int) * 137438953472 - (160565643479 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G035082P05LogUp - q11EdgeS001G035082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1284525147832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (160565643479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1284525147832 : Int) = (1 : Int) * 1099511627776 * (160565643479 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G035082P05LogUp - q11EdgeS001G035082P05LogDown) / q11EdgeS001G035082P05LogDown) = N3.frac (1) (1284525147832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (72651578952217550284355048770664293816530278184148644854785161157473923332106371696017799729508738480221101917523569139797820227026477068388061413376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((98561652709045237836092227609199179743324093560261898778154751368325073469407691126147665754691192520463598427325502299881874088 : Int) * 72651578952217550284355048770664293816530278184148644854785161157473923332106371696017799729508738480221101917523569139797820227026477068388061413376 - (541346369062888693595453748200041302597009165801811330439526931828134933162481807278994994964399859286015089144296309999992196719980407 : Int) * 633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135) * (27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760 : Int) = (4350111979413147896779556987400710478003546850311158386024468442145430610890187678909595444860288896597071453054875891663270057661948805757289082166793 : Int) * 633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135 * 72651578952217550284355048770664293816530278184148644854785161157473923332106371696017799729508738480221101917523569139797820227026477068388061413376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogP6) / ((1 : Rat) - (q11EdgeS001G035082P05LogY ^ 2))))) = N3.frac (4350111979413147896779556987400710478003546850311158386024468442145430610890187678909595444860288896597071453054875891663270057661948805757289082166793) (27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G035082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2667508878383994756648702027960372268616119108285639597806194977343317077909560499474225320421301299561035560440690433389869765034217230923595776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4350111979413147896779556987400710478003546850311158386024468442145430610890187678909595444860288896597071453054875891663270057661948805757289082166793 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760) * (2667508878383994756648702027960372268616119108285639597806194977343317077909560499474225320421301299561035560440690433389869765034217230923595776000000000000000000000 : Int) = (2263835264996235296335622022874085085674731919790403701088272527601928346885561448224147393582285058430658482563451909750108728357557035645793685535075737660438988217 : Int) * 27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogP6) / ((1 : Rat) - (q11EdgeS001G035082P05LogY ^ 2))))) + ((q11EdgeS001G035082P05LogK : Rat) * L2.lo)) = N3.frac (2263835264996235296335622022874085085674731919790403701088272527601928346885561448224147393582285058430658482563451909750108728357557035645793685535075737660438988217) (2667508878383994756648702027960372268616119108285639597806194977343317077909560499474225320421301299561035560440690433389869765034217230923595776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (72651578952217550284355048770664293816530278184148644854785161157473923332106371696017799729508738480221101917523569139797820227026477068388061413376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((98561652709045237836092227609199179743324093560261898778154751368325073469407691126147665754691192520463598427325502299881874088 : Int) * 72651578952217550284355048770664293816530278184148644854785161157473923332106371696017799729508738480221101917523569139797820227026477068388061413376 + (541346369062888693595453748200041302597009165801811330439526931828134933162481807278994994964399859286015089144296309999992196719980407 : Int) * 633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135) * (27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760 : Int) = (4350111979413564733483735411694778977389660882114158083082135836869869046627695342808130555851893722743194040946526123281911165820648799748763467080183 : Int) * 633743222019516038821413535847149817839206815288531943467185980544975740287393086242223546476488103013168342051588684633382896135 * 72651578952217550284355048770664293816530278184148644854785161157473923332106371696017799729508738480221101917523569139797820227026477068388061413376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogP6) / ((1 : Rat) - (q11EdgeS001G035082P05LogY ^ 2))))) = N3.frac (4350111979413564733483735411694778977389660882114158083082135836869869046627695342808130555851893722743194040946526123281911165820648799748763467080183) (27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1284525147832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4350111979413564733483735411694778977389660882114158083082135836869869046627695342808130555851893722743194040946526123281911165820648799748763467080183 : Int) * 1284525147832 + (1 : Int) * 27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760) * (27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760 : Int) = (4350111979435339984784819319378662477557302739093612088348092296878212123712418247301312499423948584074695260429523219973544085383401098058728185487863 : Int) * 27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760 * 1284525147832 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogP6) / ((1 : Rat) - (q11EdgeS001G035082P05LogY ^ 2))))) + ((q11EdgeS001G035082P05LogUp - q11EdgeS001G035082P05LogDown) / q11EdgeS001G035082P05LogDown)) = N3.frac (4350111979435339984784819319378662477557302739093612088348092296878212123712418247301312499423948584074695260429523219973544085383401098058728185487863) (27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G035082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2667508878383994756648702027960372268616119108285639597806194977343317077909560499474225320421301299561035560440690433389869765034217230923595776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4350111979435339984784819319378662477557302739093612088348092296878212123712418247301312499423948584074695260429523219973544085383401098058728185487863 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760) * (2667508878383994756648702027960372268616119108285639597806194977343317077909560499474225320421301299561035560440690433389869765034217230923595776000000000000000000000 : Int) = (2263835264998351698774094121212646692693510967046793267075190787397468082783705488850420025708761407362981047667984932881017613546584713794088254942393394527593052743 : Int) * 27970857896603756859476693776705753119364157100897228269092287045627460482860953102966852895860864314885124238246574118822160787405193671329403644149760 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogP6) / ((1 : Rat) - (q11EdgeS001G035082P05LogY ^ 2))))) + ((q11EdgeS001G035082P05LogUp - q11EdgeS001G035082P05LogDown) / q11EdgeS001G035082P05LogDown)) + ((q11EdgeS001G035082P05LogK : Rat) * L2.hi)) = N3.frac (2263835264998351698774094121212646692693510967046793267075190787397468082783705488850420025708761407362981047667984932881017613546584713794088254942393394527593052743) (2667508878383994756648702027960372268616119108285639597806194977343317077909560499474225320421301299561035560440690433389869765034217230923595776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2667508878383994756648702027960372268616119108285639597806194977343317077909560499474225320421301299561035560440690433389869765034217230923595776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (933122741372 : Int) * 2667508878383994756648702027960372268616119108285639597806194977343317077909560499474225320421301299561035560440690433389869765034217230923595776000000000000000000000 ≤ (2263835264996235296335622022874085085674731919790403701088272527601928346885561448224147393582285058430658482563451909750108728357557035645793685535075737660438988217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 900844573374638487800833364229089370004101402429295064564665097866851571529549579866217762756897793289668873667855306616653312083408569413745186473217893208153915392 rfl
  have hInt114 : (2263835264996235296335622022874085085674731919790403701088272527601928346885561448224147393582285058430658482563451909750108728357557035645793685535075737660438988217 : Int) * 1099511627776 < ((933122741372 : Int)+1) * 2667508878383994756648702027960372268616119108285639597806194977343317077909560499474225320421301299561035560440690433389869765034217230923595776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1766664305009356268847868663731282898612017705856344533241529879476465506380010919608007557664403506271366686772835126773216452950808661509850589526782106791846084607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogP6) / ((1 : Rat) - (q11EdgeS001G035082P05LogY ^ 2))))) + ((q11EdgeS001G035082P05LogK : Rat) * L2.lo))) = N3.frac (933122741372) 1099511627776 := root129_rdn_cert (933122741372 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2667508878383994756648702027960372268616119108285639597806194977343317077909560499474225320421301299561035560440690433389869765034217230923595776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((933122741374 : Int)-1) * 2667508878383994756648702027960372268616119108285639597806194977343317077909560499474225320421301299561035560440690433389869765034217230923595776000000000000000000000 < (2263835264998351698774094121212646692693510967046793267075190787397468082783705488850420025708761407362981047667984932881017613546584713794088254942393394527593052743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560344785144196261742349019944893950343300809202315216409622082381029939926885301334035164078939712109473172239053165756103402598378865870997878384007968764951789567 rfl
  have hInt118 : (2263835264998351698774094121212646692693510967046793267075190787397468082783705488850420025708761407362981047667984932881017613546584713794088254942393394527593052743 : Int) * 1099511627776 ≤ (933122741374 : Int) * 2667508878383994756648702027960372268616119108285639597806194977343317077909560499474225320421301299561035560440690433389869765034217230923595776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2107164093239798494906353008015478318272818299083324381396572894962287137982675198140190156342361587451562388201637267633766362435838365052597897615992031235048210432 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogP6) / ((1 : Rat) - (q11EdgeS001G035082P05LogY ^ 2))))) + ((q11EdgeS001G035082P05LogUp - q11EdgeS001G035082P05LogDown) / q11EdgeS001G035082P05LogDown)) + ((q11EdgeS001G035082P05LogK : Rat) * L2.hi))) = N3.frac (933122741374) 1099511627776 := root129_rup_cert (933122741374 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G035082P05LogPositive.lo = N3.frac (233280685343) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G035082P05LogPositive.hi = N3.frac (466561370687) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (933122741372 : Int) * 274877906944 = (233280685343 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogP6) / ((1 : Rat) - (q11EdgeS001G035082P05LogY ^ 2))))) + ((q11EdgeS001G035082P05LogK : Rat) * L2.lo))) = q11EdgeS001G035082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (933122741374 : Int) * 549755813888 = (466561370687 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P05LogY * q11EdgeS001G035082P05LogP6) / ((1 : Rat) - (q11EdgeS001G035082P05LogY ^ 2))))) + ((q11EdgeS001G035082P05LogUp - q11EdgeS001G035082P05LogDown) / q11EdgeS001G035082P05LogDown)) + ((q11EdgeS001G035082P05LogK : Rat) * L2.hi))) = q11EdgeS001G035082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G035082P05LogValue : QI := ⟨((233280685343 : Rat) / 274877906944), ((466561370687 : Rat) / 549755813888)⟩
theorem q11EdgeS001G035082P05LogValue_exact : logI q11EdgeS001G035082P05LogArgument = q11EdgeS001G035082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082P05LogArgument q11EdgeS001G035082P05LogK q11EdgeS001G035082P05LogPositive q11EdgeS001G035082P05LogValue q11EdgeS001G035082P05LogK_exact q11EdgeS001G035082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P05LogArgument = N3.frac (14701683711265659725137025428687785859909529) (6292080857931415284879474074135326506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6292080857931415284879474074135326506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6292080857931415284879474074135326506249999 rfl
  have hInt7 : (0 : Int) * 6292080857931415284879474074135326506250000 < (14701683711265659725137025428687785859909529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14701683711265659725137025428687785859909528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P05LogPositive.lo = N3.frac (233280685343) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G035082P05LogPositive.hi = N3.frac (466561370687) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G035082P05LogValue.lo = N3.frac (233280685343) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G035082P05LogValue.hi = N3.frac (466561370687) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (233280685343 : Int) * 274877906944 = (233280685343 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G035082P05LogPositive.lo = q11EdgeS001G035082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (466561370687 : Int) * 549755813888 = (466561370687 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G035082P05LogPositive.hi = q11EdgeS001G035082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082P05AtanMagnitude : Rat := ((3819886215583844833477 : Rat) / 331893072025000000000)
def q11EdgeS001G035082P05AtanReduced : Rat := ((331893072025000000000 : Rat) / 3819886215583844833477)
def q11EdgeS001G035082P05AtanRatio : Rat := ((331893072025000000000 : Rat) / 3819886215583844833477)
def q11EdgeS001G035082P05AtanDown : Rat := ((23882929443 : Rat) / 274877906944)
def q11EdgeS001G035082P05AtanUp : Rat := ((95531717773 : Rat) / 1099511627776)
def q11EdgeS001G035082P05AtanIndex : Nat := 0
theorem q11EdgeS001G035082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082P05AtanArgument = q11EdgeS001G035082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082P05AtanArgument = N3.frac (3819886215583844833477) (331893072025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (331893072025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331893072024999999999 rfl
  have hInt5 : (0 : Int) * 331893072025000000000 ≤ (3819886215583844833477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3819886215583844833477 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082P05AtanMagnitude = N3.frac (3819886215583844833477) (331893072025000000000) := rfl
  have hInt8 : (331893072025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (331893072025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3819886215583844833477 : Int) * 331893072025000000000 = (3819886215583844833477 : Int) * 331893072025000000000 := rfl
  have hBridge11 : q11EdgeS001G035082P05AtanArgument = q11EdgeS001G035082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082P05AtanMagnitude = q11EdgeS001G035082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G035082P05AtanMagnitude = N3.frac (3819886215583844833477) (331893072025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (331893072025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331893072024999999999 rfl
  have hInt5 : (1 : Int) * 331893072025000000000 < (3819886215583844833477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3487993143558844833476 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (331893072025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3819886215583844833477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3819886215583844833477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 331893072025000000000 * (3819886215583844833477 : Int) = (331893072025000000000 : Int) * 1 * (3819886215583844833477 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082P05AtanMagnitude) = N3.frac (331893072025000000000) (3819886215583844833477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082P05AtanReduced = N3.frac (331893072025000000000) (3819886215583844833477) := rfl
  have hInt14 : (3819886215583844833477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3819886215583844833477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (331893072025000000000 : Int) * 3819886215583844833477 = (331893072025000000000 : Int) * 3819886215583844833477 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082P05AtanMagnitude) = q11EdgeS001G035082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082P05AtanIndex_exact : atIdx q11EdgeS001G035082P05AtanReduced = q11EdgeS001G035082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G035082P05AtanReduced = N3.frac (331893072025000000000) (3819886215583844833477) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3819886215583844833477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3819886215583844833476 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (331893072025000000000 : Int) * 8 < (1 : Int) * 3819886215583844833477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1164741639383844833476 rfl
  have hBridge13 : q11EdgeS001G035082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082P05AtanIndex]
theorem q11EdgeS001G035082P05AtanRatio_exact : (q11EdgeS001G035082P05AtanReduced - (q11EdgeS001G035082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082P05AtanReduced * ((q11EdgeS001G035082P05AtanIndex : Rat) / 4)) = q11EdgeS001G035082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G035082P05AtanReduced = N3.frac (331893072025000000000) (3819886215583844833477) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3819886215583844833477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3819886215583844833477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((331893072025000000000 : Int) * 1 - (0 : Int) * 3819886215583844833477) * (3819886215583844833477 : Int) = (331893072025000000000 : Int) * 3819886215583844833477 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082P05AtanReduced - ((q11EdgeS001G035082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (331893072025000000000) (3819886215583844833477) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3819886215583844833477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (331893072025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3819886215583844833477 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082P05AtanReduced * ((q11EdgeS001G035082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082P05AtanReduced * ((q11EdgeS001G035082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3819886215583844833477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3819886215583844833477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (331893072025000000000 : Int) * 1 * (3819886215583844833477 : Int) = (331893072025000000000 : Int) * 3819886215583844833477 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P05AtanReduced - ((q11EdgeS001G035082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P05AtanReduced * ((q11EdgeS001G035082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (331893072025000000000) (3819886215583844833477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082P05AtanRatio = N3.frac (331893072025000000000) (3819886215583844833477) := rfl
  have hInt35 : (3819886215583844833477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3819886215583844833477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (331893072025000000000 : Int) * 3819886215583844833477 = (331893072025000000000 : Int) * 3819886215583844833477 := rfl
  have hBridge38 : ((q11EdgeS001G035082P05AtanReduced - ((q11EdgeS001G035082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P05AtanReduced * ((q11EdgeS001G035082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082P05AtanDown_exact : rdn q11EdgeS001G035082P05AtanRatio = q11EdgeS001G035082P05AtanDown := by
  have hBridge1 : q11EdgeS001G035082P05AtanRatio = N3.frac (331893072025000000000) (3819886215583844833477) := rfl
  have hInt2 : 0 < (3819886215583844833477 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95531717772 : Int) * 3819886215583844833477 ≤ (331893072025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1475945732034898546756 rfl
  have hInt4 : (331893072025000000000 : Int) * 1099511627776 < ((95531717772 : Int)+1) * 3819886215583844833477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2343940483548946286720 rfl
  have hBridge5 : (rdn q11EdgeS001G035082P05AtanRatio) = N3.frac (95531717772) 1099511627776 := root129_rdn_cert (95531717772 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95531717772 : Int) * 274877906944 = (23882929443 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082P05AtanRatio) = q11EdgeS001G035082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082P05AtanUp_exact : rup q11EdgeS001G035082P05AtanRatio = q11EdgeS001G035082P05AtanUp := by
  have hBridge1 : q11EdgeS001G035082P05AtanRatio = N3.frac (331893072025000000000) (3819886215583844833477) := rfl
  have hInt2 : 0 < (3819886215583844833477 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((95531717773 : Int)-1) * 3819886215583844833477 < (331893072025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1475945732034898546755 rfl
  have hInt4 : (331893072025000000000 : Int) * 1099511627776 ≤ (95531717773 : Int) * 3819886215583844833477 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343940483548946286721 rfl
  have hBridge5 : (rup q11EdgeS001G035082P05AtanRatio) = N3.frac (95531717773) 1099511627776 := root129_rup_cert (95531717773 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P05AtanUp = N3.frac (95531717773) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95531717773 : Int) * 1099511627776 = (95531717773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082P05AtanRatio) = q11EdgeS001G035082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082P05AtanH0 : Rat := ((945735726318197155814493412823072128148142291345358018996733928909681029052884807272956449474176291935422116393676197 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G035082P05AtanH1 : Rat := ((12491609949557887369744131913379207299002635767524067321259375612008403156358258934428053335561 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G035082P05AtanH2 : Rat := ((33036598718543010335617280184323179854613990681740406997583608936525717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G035082P05AtanH3 : Rat := ((62432450508142952015409487732969470426420006071 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G035082P05AtanH4 : Rat := ((826002952116043710998255 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G035082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P05AtanP1 : Rat := ((570394318779316290249 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G035082P05AtanP2 : Rat := ((325349678895720292373070690611463612482001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G035082P05AtanP3 : Rat := ((185577608458793674077614363312045889539445503582043150604308249 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G035082P05AtanP4 : Rat := ((105852413557548302205603652292253858860937043524175964939577200690918689127548964001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G035082P05AtanP5 : Rat := ((60377615322304227836194686374048659271897024228368959572904710737846887959349218807540495329362568326249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G035082P05AtanP6 : Rat := ((34439048761285329412202195153421101338157710031356995290351523118681407075390681671809413208142585863097948003077159809446001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G035082P05AtanH6_exact : hsum (-q11EdgeS001G035082P05AtanDown ^ 2) 6 0 = q11EdgeS001G035082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge8 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (-570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082P05AtanH5_exact : hsum (-q11EdgeS001G035082P05AtanDown ^ 2) 5 1 = q11EdgeS001G035082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge8 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (-570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-570394318779316290249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH6)) = q11EdgeS001G035082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P05AtanDown ^ 2) 5 0 q11EdgeS001G035082P05AtanH6 q11EdgeS001G035082P05AtanH5 q11EdgeS001G035082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ae9005912d74be8b : q11EdgeS001G035082P05AtanH4 = N3.frac (826002952116043710998255) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanH4_exact : hsum (-q11EdgeS001G035082P05AtanDown ^ 2) 4 2 = q11EdgeS001G035082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge8 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (-570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P05AtanH4 = N3.frac (826002952116043710998255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ae9005912d74be8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-570394318779316290249 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-570394318779316290249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH5) = N3.frac (-570394318779316290249) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-570394318779316290249 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826002952116043710998255 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH5)) = N3.frac (826002952116043710998255) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826002952116043710998255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826002952116043710998255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH5)) = q11EdgeS001G035082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P05AtanDown ^ 2) 4 1 q11EdgeS001G035082P05AtanH5 q11EdgeS001G035082P05AtanH4 q11EdgeS001G035082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fcce751a3a272695 : q11EdgeS001G035082P05AtanH3 = N3.frac (62432450508142952015409487732969470426420006071) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanH3_exact : hsum (-q11EdgeS001G035082P05AtanDown ^ 2) 3 3 = q11EdgeS001G035082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge8 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (-570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P05AtanH3 = N3.frac (62432450508142952015409487732969470426420006071) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fcce751a3a272695
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P05AtanH4 = N3.frac (826002952116043710998255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ae9005912d74be8b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-570394318779316290249 : Int) * (826002952116043710998255 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-52349710131326107307870703258330796345835055 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH4) = N3.frac (-52349710131326107307870703258330796345835055) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-52349710131326107307870703258330796345835055 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62432450508142952015409487732969470426420006071 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH4)) = N3.frac (62432450508142952015409487732969470426420006071) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62432450508142952015409487732969470426420006071 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62432450508142952015409487732969470426420006071 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH4)) = q11EdgeS001G035082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P05AtanDown ^ 2) 3 2 q11EdgeS001G035082P05AtanH4 q11EdgeS001G035082P05AtanH3 q11EdgeS001G035082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_08b5146b8ccaaf15 : q11EdgeS001G035082P05AtanH2 = N3.frac (33036598718543010335617280184323179854613990681740406997583608936525717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanH2_exact : hsum (-q11EdgeS001G035082P05AtanDown ^ 2) 2 4 = q11EdgeS001G035082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge8 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (-570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P05AtanH2 = N3.frac (33036598718543010335617280184323179854613990681740406997583608936525717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_08b5146b8ccaaf15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P05AtanH3 = N3.frac (62432450508142952015409487732969470426420006071) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fcce751a3a272695
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-570394318779316290249 : Int) * (62432450508142952015409487732969470426420006071 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-35611115077315578282496480577001027061394249365915659827207778101679 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH3) = N3.frac (-35611115077315578282496480577001027061394249365915659827207778101679) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-35611115077315578282496480577001027061394249365915659827207778101679 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33036598718543010335617280184323179854613990681740406997583608936525717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH3)) = N3.frac (33036598718543010335617280184323179854613990681740406997583608936525717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33036598718543010335617280184323179854613990681740406997583608936525717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33036598718543010335617280184323179854613990681740406997583608936525717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH3)) = q11EdgeS001G035082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P05AtanDown ^ 2) 2 3 q11EdgeS001G035082P05AtanH3 q11EdgeS001G035082P05AtanH2 q11EdgeS001G035082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_679d3c20dcf36204 : q11EdgeS001G035082P05AtanH1 = N3.frac (12491609949557887369744131913379207299002635767524067321259375612008403156358258934428053335561) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanH1_exact : hsum (-q11EdgeS001G035082P05AtanDown ^ 2) 1 5 = q11EdgeS001G035082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge8 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (-570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P05AtanH1 = N3.frac (12491609949557887369744131913379207299002635767524067321259375612008403156358258934428053335561) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_679d3c20dcf36204
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P05AtanH2 = N3.frac (33036598718543010335617280184323179854613990681740406997583608936525717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_08b5146b8ccaaf15
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-570394318779316290249 : Int) * (33036598718543010335617280184323179854613990681740406997583608936525717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-18843888220848973889831175740854057691469845819366660886416518671528550061298391887224833533 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH2) = N3.frac (-18843888220848973889831175740854057691469845819366660886416518671528550061298391887224833533) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-18843888220848973889831175740854057691469845819366660886416518671528550061298391887224833533 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12491609949557887369744131913379207299002635767524067321259375612008403156358258934428053335561 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH2)) = N3.frac (12491609949557887369744131913379207299002635767524067321259375612008403156358258934428053335561) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12491609949557887369744131913379207299002635767524067321259375612008403156358258934428053335561 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12491609949557887369744131913379207299002635767524067321259375612008403156358258934428053335561 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH2)) = q11EdgeS001G035082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P05AtanDown ^ 2) 1 4 q11EdgeS001G035082P05AtanH2 q11EdgeS001G035082P05AtanH1 q11EdgeS001G035082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_770db7f69e505b4c : q11EdgeS001G035082P05AtanH0 = N3.frac (945735726318197155814493412823072128148142291345358018996733928909681029052884807272956449474176291935422116393676197) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanH0_exact : hsum (-q11EdgeS001G035082P05AtanDown ^ 2) 0 6 = q11EdgeS001G035082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge8 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (-570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P05AtanH0 = N3.frac (945735726318197155814493412823072128148142291345358018996733928909681029052884807272956449474176291935422116393676197) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_770db7f69e505b4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P05AtanH1 = N3.frac (12491609949557887369744131913379207299002635767524067321259375612008403156358258934428053335561) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_679d3c20dcf36204
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-570394318779316290249 : Int) * (12491609949557887369744131913379207299002635767524067321259375612008403156358258934428053335561 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-2375047782545000230970989586633579036588934850216791450771881129981651073766823064199332283991990671487369623081563 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH1) = N3.frac (-2375047782545000230970989586633579036588934850216791450771881129981651073766823064199332283991990671487369623081563) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-2375047782545000230970989586633579036588934850216791450771881129981651073766823064199332283991990671487369623081563 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (945735726318197155814493412823072128148142291345358018996733928909681029052884807272956449474176291935422116393676197 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH1)) = N3.frac (945735726318197155814493412823072128148142291345358018996733928909681029052884807272956449474176291935422116393676197) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (945735726318197155814493412823072128148142291345358018996733928909681029052884807272956449474176291935422116393676197 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (945735726318197155814493412823072128148142291345358018996733928909681029052884807272956449474176291935422116393676197 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P05AtanDown ^ 2)) * q11EdgeS001G035082P05AtanH1)) = q11EdgeS001G035082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P05AtanDown ^ 2) 0 5 q11EdgeS001G035082P05AtanH1 q11EdgeS001G035082P05AtanH0 q11EdgeS001G035082P05AtanH1_exact hBridge33
theorem q11EdgeS001G035082P05AtanP0_exact : (q11EdgeS001G035082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G035082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f1021aebaff32881 : q11EdgeS001G035082P05AtanP1 = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanP1_exact : (q11EdgeS001G035082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G035082P05AtanP1 = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f1021aebaff32881
  have hBridge2 : q11EdgeS001G035082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge10 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (570394318779316290249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P05AtanP0 * (q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (570394318779316290249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (570394318779316290249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P05AtanP0 * (q11EdgeS001G035082P05AtanDown ^ 2)) = q11EdgeS001G035082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P05AtanDown ^ 2) 0 q11EdgeS001G035082P05AtanP0 q11EdgeS001G035082P05AtanP1 q11EdgeS001G035082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3a84781dea1e8844 : q11EdgeS001G035082P05AtanP2 = N3.frac (325349678895720292373070690611463612482001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanP2_exact : (q11EdgeS001G035082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G035082P05AtanP2 = N3.frac (325349678895720292373070690611463612482001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3a84781dea1e8844
  have hBridge2 : q11EdgeS001G035082P05AtanP1 = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f1021aebaff32881
  have hBridge3 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge10 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (570394318779316290249 : Int) * (570394318779316290249 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (325349678895720292373070690611463612482001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P05AtanP1 * (q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (325349678895720292373070690611463612482001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325349678895720292373070690611463612482001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (325349678895720292373070690611463612482001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P05AtanP1 * (q11EdgeS001G035082P05AtanDown ^ 2)) = q11EdgeS001G035082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P05AtanDown ^ 2) 1 q11EdgeS001G035082P05AtanP1 q11EdgeS001G035082P05AtanP2 q11EdgeS001G035082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_125b5caae1376d32 : q11EdgeS001G035082P05AtanP3 = N3.frac (185577608458793674077614363312045889539445503582043150604308249) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanP3_exact : (q11EdgeS001G035082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G035082P05AtanP3 = N3.frac (185577608458793674077614363312045889539445503582043150604308249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_125b5caae1376d32
  have hBridge2 : q11EdgeS001G035082P05AtanP2 = N3.frac (325349678895720292373070690611463612482001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3a84781dea1e8844
  have hBridge3 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge10 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325349678895720292373070690611463612482001 : Int) * (570394318779316290249 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (185577608458793674077614363312045889539445503582043150604308249 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P05AtanP2 * (q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (185577608458793674077614363312045889539445503582043150604308249) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185577608458793674077614363312045889539445503582043150604308249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (185577608458793674077614363312045889539445503582043150604308249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P05AtanP2 * (q11EdgeS001G035082P05AtanDown ^ 2)) = q11EdgeS001G035082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P05AtanDown ^ 2) 2 q11EdgeS001G035082P05AtanP2 q11EdgeS001G035082P05AtanP3 q11EdgeS001G035082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_86d5aa6c2cb7c403 : q11EdgeS001G035082P05AtanP4 = N3.frac (105852413557548302205603652292253858860937043524175964939577200690918689127548964001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanP4_exact : (q11EdgeS001G035082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G035082P05AtanP4 = N3.frac (105852413557548302205603652292253858860937043524175964939577200690918689127548964001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_86d5aa6c2cb7c403
  have hBridge2 : q11EdgeS001G035082P05AtanP3 = N3.frac (185577608458793674077614363312045889539445503582043150604308249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_125b5caae1376d32
  have hBridge3 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge10 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (185577608458793674077614363312045889539445503582043150604308249 : Int) * (570394318779316290249 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (105852413557548302205603652292253858860937043524175964939577200690918689127548964001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P05AtanP3 * (q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (105852413557548302205603652292253858860937043524175964939577200690918689127548964001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105852413557548302205603652292253858860937043524175964939577200690918689127548964001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (105852413557548302205603652292253858860937043524175964939577200690918689127548964001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P05AtanP3 * (q11EdgeS001G035082P05AtanDown ^ 2)) = q11EdgeS001G035082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P05AtanDown ^ 2) 3 q11EdgeS001G035082P05AtanP3 q11EdgeS001G035082P05AtanP4 q11EdgeS001G035082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_258b6a54c02c89a4 : q11EdgeS001G035082P05AtanP5 = N3.frac (60377615322304227836194686374048659271897024228368959572904710737846887959349218807540495329362568326249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanP5_exact : (q11EdgeS001G035082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G035082P05AtanP5 = N3.frac (60377615322304227836194686374048659271897024228368959572904710737846887959349218807540495329362568326249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_258b6a54c02c89a4
  have hBridge2 : q11EdgeS001G035082P05AtanP4 = N3.frac (105852413557548302205603652292253858860937043524175964939577200690918689127548964001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_86d5aa6c2cb7c403
  have hBridge3 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge10 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105852413557548302205603652292253858860937043524175964939577200690918689127548964001 : Int) * (570394318779316290249 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (60377615322304227836194686374048659271897024228368959572904710737846887959349218807540495329362568326249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P05AtanP4 * (q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (60377615322304227836194686374048659271897024228368959572904710737846887959349218807540495329362568326249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60377615322304227836194686374048659271897024228368959572904710737846887959349218807540495329362568326249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (60377615322304227836194686374048659271897024228368959572904710737846887959349218807540495329362568326249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P05AtanP4 * (q11EdgeS001G035082P05AtanDown ^ 2)) = q11EdgeS001G035082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P05AtanDown ^ 2) 4 q11EdgeS001G035082P05AtanP4 q11EdgeS001G035082P05AtanP5 q11EdgeS001G035082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e24f9bf32f232b7a : q11EdgeS001G035082P05AtanP6 = N3.frac (34439048761285329412202195153421101338157710031356995290351523118681407075390681671809413208142585863097948003077159809446001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanP6_exact : (q11EdgeS001G035082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G035082P05AtanP6 = N3.frac (34439048761285329412202195153421101338157710031356995290351523118681407075390681671809413208142585863097948003077159809446001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e24f9bf32f232b7a
  have hBridge2 : q11EdgeS001G035082P05AtanP5 = N3.frac (60377615322304227836194686374048659271897024228368959572904710737846887959349218807540495329362568326249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_258b6a54c02c89a4
  have hBridge3 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23882929443 : Int) * (23882929443 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (570394318779316290249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P05AtanDown ^ 2) = (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanDown) := pow_two q11EdgeS001G035082P05AtanDown
  have hBridge10 : (q11EdgeS001G035082P05AtanDown ^ 2) = N3.frac (570394318779316290249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60377615322304227836194686374048659271897024228368959572904710737846887959349218807540495329362568326249 : Int) * (570394318779316290249 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (34439048761285329412202195153421101338157710031356995290351523118681407075390681671809413208142585863097948003077159809446001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P05AtanP5 * (q11EdgeS001G035082P05AtanDown ^ 2)) = N3.frac (34439048761285329412202195153421101338157710031356995290351523118681407075390681671809413208142585863097948003077159809446001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34439048761285329412202195153421101338157710031356995290351523118681407075390681671809413208142585863097948003077159809446001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (34439048761285329412202195153421101338157710031356995290351523118681407075390681671809413208142585863097948003077159809446001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P05AtanP5 * (q11EdgeS001G035082P05AtanDown ^ 2)) = q11EdgeS001G035082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P05AtanDown ^ 2) 5 q11EdgeS001G035082P05AtanP5 q11EdgeS001G035082P05AtanP6 q11EdgeS001G035082P05AtanP5_exact hBridge19
def q11EdgeS001G035082P05AtanSeries : QI := ⟨((22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573 : Rat) / (5005 * 2 ^ 494)), ((22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G035082P05AtanShifted : QI := ⟨((22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573 : Rat) / (5005 * 2 ^ 494)), ((22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G035082P05AtanPositive : QI := ⟨((7246419868203540976351812861325181040423288052164844817066669918892936966166205672000498464599005483507175347203359067110426583248516494392125495504417754326755775257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7246419868207993763952949756131701561235435915018652725353384126875571394890405624844530544812386359370006696476783378949197051972214880332540467307512708209795591399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G035082P05AtanValue : QI := ⟨((1631816418411 : Rat) / 1099511627776), ((1631816418413 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_55eeb9cfe6837663 : q11EdgeS001G035082P05AtanSeries.lo = N3.frac (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5307f3c7d6301bc : q11EdgeS001G035082P05AtanSeries.hi = N3.frac (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanSeries_exact : atser q11EdgeS001G035082P05AtanRatio = q11EdgeS001G035082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082P05AtanRatio q11EdgeS001G035082P05AtanDown q11EdgeS001G035082P05AtanUp q11EdgeS001G035082P05AtanH0 q11EdgeS001G035082P05AtanP6 q11EdgeS001G035082P05AtanSeries
    q11EdgeS001G035082P05AtanDown_exact q11EdgeS001G035082P05AtanUp_exact q11EdgeS001G035082P05AtanH0_exact q11EdgeS001G035082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P05AtanDown = N3.frac (23882929443) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G035082P05AtanUp = N3.frac (95531717773) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082P05AtanH0 = N3.frac (945735726318197155814493412823072128148142291345358018996733928909681029052884807272956449474176291935422116393676197) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_770db7f69e505b4c
  have hBridge7 : q11EdgeS001G035082P05AtanP6 = N3.frac (34439048761285329412202195153421101338157710031356995290351523118681407075390681671809413208142585863097948003077159809446001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e24f9bf32f232b7a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (23882929443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23882929443 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (23882929443 : Int) * (945735726318197155814493412823072128148142291345358018996733928909681029052884807272956449474176291935422116393676197 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (22586939623381860839280823375241703079061936595725535113273250071594089936505680967706672124803546830837056318251902224339568271 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanH0) = N3.frac (22586939623381860839280823375241703079061936595725535113273250071594089936505680967706672124803546830837056318251902224339568271) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23882929443 : Int) * (34439048761285329412202195153421101338157710031356995290351523118681407075390681671809413208142585863097948003077159809446001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (822505371649814072342637690098872723326573472285352436063948725311051360377516632027497497793301651251937549555574554613834166801507443 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanP6) = N3.frac (822505371649814072342637690098872723326573472285352436063948725311051360377516632027497497793301651251937549555574554613834166801507443) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (822505371649814072342637690098872723326573472285352436063948725311051360377516632027497497793301651251937549555574554613834166801507443 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (822505371649814072342637690098872723326573472285352436063948725311051360377516632027497497793301651251937549555574554613834166801507443 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanP6) / (13 : Rat)) = N3.frac (822505371649814072342637690098872723326573472285352436063948725311051360377516632027497497793301651251937549555574554613834166801507443) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((22586939623381860839280823375241703079061936595725535113273250071594089936505680967706672124803546830837056318251902224339568271 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (822505371649814072342637690098872723326573472285352436063948725311051360377516632027497497793301651251937549555574554613834166801507443 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanH0) - ((q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanP6) / (13 : Rat))) = N3.frac (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((22586939623381860839280823375241703079061936595725535113273250071594089936505680967706672124803546830837056318251902224339568271 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (822505371649814072342637690098872723326573472285352436063948725311051360377516632027497497793301651251937549555574554613834166801507443 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (22186071778636552690910410401858978742959927222311572839871390940009556152259208489284524623999304530022511751464609802648649227351524160482671238205683 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanH0) + ((q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanP6) / (13 : Rat))) = N3.frac (22186071778636552690910410401858978742959927222311572839871390940009556152259208489284524623999304530022511751464609802648649227351524160482671238205683) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((95531717773 : Int) * 274877906944 - (23882929443 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G035082P05AtanUp - q11EdgeS001G035082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((22186071778636552690910410401858978742959927222311572839871390940009556152259208489284524623999304530022511751464609802648649227351524160482671238205683 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanH0) + ((q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P05AtanUp - q11EdgeS001G035082P05AtanDown)) = N3.frac (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082P05AtanSeries.lo = N3.frac (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55eeb9cfe6837663
  have hBridge52 : q11EdgeS001G035082P05AtanSeries.hi = N3.frac (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5307f3c7d6301bc
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanH0) - ((q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanP6) / (13 : Rat))) = q11EdgeS001G035082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanH0) + ((q11EdgeS001G035082P05AtanDown * q11EdgeS001G035082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P05AtanUp - q11EdgeS001G035082P05AtanDown)) = q11EdgeS001G035082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_365034664d881933 : q11EdgeS001G035082P05AtanShifted.lo = N3.frac (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9bf2129d3729c992 : q11EdgeS001G035082P05AtanShifted.hi = N3.frac (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanShifted_exact : atanS q11EdgeS001G035082P05AtanReduced = q11EdgeS001G035082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082P05AtanReduced q11EdgeS001G035082P05AtanRatio q11EdgeS001G035082P05AtanIndex q11EdgeS001G035082P05AtanSeries q11EdgeS001G035082P05AtanShifted
    q11EdgeS001G035082P05AtanIndex_exact q11EdgeS001G035082P05AtanRatio_exact q11EdgeS001G035082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P05AtanSeries.lo = N3.frac (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55eeb9cfe6837663
  have hBridge5 : q11EdgeS001G035082P05AtanSeries.hi = N3.frac (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5307f3c7d6301bc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082P05AtanSeries.lo) = N3.frac (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082P05AtanSeries.hi) = N3.frac (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082P05AtanShifted.lo = N3.frac (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_365034664d881933
  have hBridge17 : q11EdgeS001G035082P05AtanShifted.hi = N3.frac (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9bf2129d3729c992
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082P05AtanSeries.lo) = q11EdgeS001G035082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082P05AtanSeries.hi) = q11EdgeS001G035082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b94cdd01584082cb : q11EdgeS001G035082P05AtanPositive.lo = N3.frac (7246419868203540976351812861325181040423288052164844817066669918892936966166205672000498464599005483507175347203359067110426583248516494392125495504417754326755775257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7fe812e75f75234 : q11EdgeS001G035082P05AtanPositive.hi = N3.frac (7246419868207993763952949756131701561235435915018652725353384126875571394890405624844530544812386359370006696476783378949197051972214880332540467307512708209795591399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G035082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P05AtanPositive_exact : atanP q11EdgeS001G035082P05AtanMagnitude = q11EdgeS001G035082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082P05AtanMagnitude q11EdgeS001G035082P05AtanReduced q11EdgeS001G035082P05AtanShifted q11EdgeS001G035082P05AtanPositive
    q11EdgeS001G035082P05AtanReduced_exact q11EdgeS001G035082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P05AtanMagnitude = N3.frac (3819886215583844833477) (331893072025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (331893072025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331893072024999999999 rfl
  have hInt7 : (1 : Int) * 331893072025000000000 < (3819886215583844833477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3487993143558844833476 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082P05AtanShifted.lo = N3.frac (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_365034664d881933
  have hBridge24 : q11EdgeS001G035082P05AtanShifted.hi = N3.frac (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9bf2129d3729c992
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (22186071778869373671076779201039738145102612834755731240526752661078923092860750866053008246799150047387144496785033253569568409467193964076349084815603 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7246419868203540976351812861325181040423288052164844817066669918892936966166205672000498464599005483507175347203359067110426583248516494392125495504417754326755775257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P05AtanShifted.hi) = N3.frac (7246419868203540976351812861325181040423288052164844817066669918892936966166205672000498464599005483507175347203359067110426583248516494392125495504417754326755775257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (22186071778635919361774240045023274911938551090314611378297731218633786911740718979737033936192643356949210909193145810735491434944471508174234077474573 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7246419868207993763952949756131701561235435915018652725353384126875571394890405624844530544812386359370006696476783378949197051972214880332540467307512708209795591399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P05AtanShifted.lo) = N3.frac (7246419868207993763952949756131701561235435915018652725353384126875571394890405624844530544812386359370006696476783378949197051972214880332540467307512708209795591399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082P05AtanPositive.lo = N3.frac (7246419868203540976351812861325181040423288052164844817066669918892936966166205672000498464599005483507175347203359067110426583248516494392125495504417754326755775257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b94cdd01584082cb
  have hBridge46 : q11EdgeS001G035082P05AtanPositive.hi = N3.frac (7246419868207993763952949756131701561235435915018652725353384126875571394890405624844530544812386359370006696476783378949197051972214880332540467307512708209795591399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7fe812e75f75234
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7246419868203540976351812861325181040423288052164844817066669918892936966166205672000498464599005483507175347203359067110426583248516494392125495504417754326755775257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7246419868203540976351812861325181040423288052164844817066669918892936966166205672000498464599005483507175347203359067110426583248516494392125495504417754326755775257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P05AtanShifted.hi) = q11EdgeS001G035082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7246419868207993763952949756131701561235435915018652725353384126875571394890405624844530544812386359370006696476783378949197051972214880332540467307512708209795591399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7246419868207993763952949756131701561235435915018652725353384126875571394890405624844530544812386359370006696476783378949197051972214880332540467307512708209795591399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P05AtanShifted.lo) = q11EdgeS001G035082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082P05AtanValue_exact : atanI q11EdgeS001G035082P05AtanArgument = q11EdgeS001G035082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082P05AtanArgument q11EdgeS001G035082P05AtanMagnitude q11EdgeS001G035082P05AtanPositive q11EdgeS001G035082P05AtanValue
    q11EdgeS001G035082P05AtanMagnitude_exact q11EdgeS001G035082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P05AtanArgument = N3.frac (3819886215583844833477) (331893072025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (331893072025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331893072024999999999 rfl
  have hInt7 : (0 : Int) * 331893072025000000000 ≤ (3819886215583844833477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3819886215583844833477 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P05AtanPositive.lo = N3.frac (7246419868203540976351812861325181040423288052164844817066669918892936966166205672000498464599005483507175347203359067110426583248516494392125495504417754326755775257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b94cdd01584082cb
  have hBridge10 : q11EdgeS001G035082P05AtanPositive.hi = N3.frac (7246419868207993763952949756131701561235435915018652725353384126875571394890405624844530544812386359370006696476783378949197051972214880332540467307512708209795591399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7fe812e75f75234
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1631816418411 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7246419868203540976351812861325181040423288052164844817066669918892936966166205672000498464599005483507175347203359067110426583248516494392125495504417754326755775257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 994225086124944130148169474122166467295122155201960484359204837995030730263428191381612450174019133260011966077627579092093175986683756463208436525709442032894738432 rfl
  have hInt13 : (7246419868203540976351812861325181040423288052164844817066669918892936966166205672000498464599005483507175347203359067110426583248516494392125495504417754326755775257 : Int) * 1099511627776 < ((1631816418411 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3888384755853662469247109943101207707789794627309970956281445344169027254984361473837803814148723777882154843379447467030318423474203077273661041874290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G035082P05AtanPositive.lo) = N3.frac (1631816418411) 1099511627776 := root129_rdn_cert (1631816418411 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1631816418413 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7246419868207993763952949756131701561235435915018652725353384126875571394890405624844530544812386359370006696476783378949197051972214880332540467307512708209795591399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1007506987613154967680348473810774493400143333036887177211548523115913859859791688740004422061561557903005163999698265801791088735335114868413456758469607343075098623 rfl
  have hInt17 : (7246419868207993763952949756131701561235435915018652725353384126875571394890405624844530544812386359370006696476783378949197051972214880332540467307512708209795591399 : Int) * 1099511627776 ≤ (1631816418413 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3875102854365451631714930943412599681684773449475044263429101659048144125387997976479411842261181353239161645457376780320620510725551718868456021641530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G035082P05AtanPositive.hi) = N3.frac (1631816418413) 1099511627776 := root129_rup_cert (1631816418413 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082P05AtanValue.lo = N3.frac (1631816418411) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G035082P05AtanValue.hi = N3.frac (1631816418413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1631816418411 : Int) * 1099511627776 = (1631816418411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082P05AtanPositive.lo) = q11EdgeS001G035082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1631816418413 : Int) * 1099511627776 = (1631816418413 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082P05AtanPositive.hi) = q11EdgeS001G035082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082P05 : EV := ⟨⟨((-747969966023 : Rat) / 1099511627776), ((-747969966021 : Rat) / 1099511627776)⟩, ⟨((233280685343 : Rat) / 549755813888), ((466561370687 : Rat) / 1099511627776)⟩, ⟨((1631816418411 : Rat) / 1099511627776), ((1631816418413 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G035082P05AtU_exact : edge q11EdgeS001G035082P05U q11EdgeS001G035082Y = q11EdgeS001G035082P05 := by
  refine q11Edge082_exact q11EdgeS001G035082P05U q11EdgeS001G035082Y q11EdgeS001G035082P05LogArgument q11EdgeS001G035082P05AtanArgument q11EdgeS001G035082P05LogValue q11EdgeS001G035082P05AtanValue q11EdgeS001G035082P05
    q11EdgeS001G035082P05LogArgument_exact q11EdgeS001G035082P05AtanArgument_exact q11EdgeS001G035082P05LogValue_exact q11EdgeS001G035082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P05U = N3.frac (3819886215583844833477) (2508402052688407302500) := rfl
  have hBridge5 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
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
  have hInt17 : 0 < (2508402052688407302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2508402052688407302499 rfl
  have hInt18 : (0 : Int) * 2508402052688407302500 ≤ (3819886215583844833477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3819886215583844833477 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082P05LogValue.lo = N3.frac (233280685343) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G035082P05LogValue.hi = N3.frac (466561370687) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (233280685343 : Int) * (549755813888 : Int) = (233280685343 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.lo) = N3.frac (233280685343) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (466561370687 : Int) * (1099511627776 : Int) = (466561370687 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.hi) = N3.frac (466561370687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082P05AtanValue.lo = N3.frac (1631816418411) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G035082P05AtanValue.hi = N3.frac (1631816418413) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((233280685343 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-316475128545 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.lo) - (1 : Rat)) = N3.frac (-316475128545) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275801722406809043009666023424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3819886215583844833477 : Int) * (-316475128545 : Int) * (275801722406809043009666023424000 : Int) = (-241779796220834175179993538860193 : Int) * 2508402052688407302500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.lo) - (1 : Rat))) = N3.frac (-241779796220834175179993538860193) (275801722406809043009666023424000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (1631816418411 : Int) * (8618803825212782594052063232 : Int) = (1692464262772686122038359375 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082P05AtanValue.lo) = N3.frac (1692464262772686122038359375) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275801722406809043009666023424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275801722406809043009666023424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-241779796220834175179993538860193 : Int) * 8618803825212782594052063232 + (1692464262772686122038359375 : Int) * 275801722406809043009666023424000) * (275801722406809043009666023424000 : Int) = (-187620939812108219274766038860193 : Int) * 275801722406809043009666023424000 * 8618803825212782594052063232 := rfl
  have hBridge57 : ((q11EdgeS001G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P05AtanValue.lo)) = N3.frac (-187620939812108219274766038860193) (275801722406809043009666023424000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((466561370687 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-632950257089 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.hi) - (1 : Rat)) = N3.frac (-632950257089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3819886215583844833477 : Int) * (-632950257089 : Int) * (2758017224068090430096660234240000 : Int) = (-2417797962204521865584351543768453 : Int) * 2508402052688407302500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2417797962204521865584351543768453) (2758017224068090430096660234240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (1631816418413 : Int) * (8618803825212782594052063232 : Int) = (1692464262774760453738515625 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082P05AtanValue.hi) = N3.frac (1692464262774760453738515625) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2417797962204521865584351543768453 : Int) * 8618803825212782594052063232 + (1692464262774760453738515625 : Int) * 2758017224068090430096660234240000) * (2758017224068090430096660234240000 : Int) = (-1876209398116598520388026543768453 : Int) * 2758017224068090430096660234240000 * 8618803825212782594052063232 := rfl
  have hBridge77 : ((q11EdgeS001G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P05AtanValue.hi)) = N3.frac (-1876209398116598520388026543768453) (2758017224068090430096660234240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275801722406809043009666023424000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-747969966023 : Int) * 275801722406809043009666023424000 ≤ (-187620939812108219274766038860193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31805914722295612292325003231232 rfl
  have hInt80 : (-187620939812108219274766038860193 : Int) * 1099511627776 < ((-747969966023 : Int)+1) * 275801722406809043009666023424000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243995807684513430717341020192767 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P05AtanValue.lo))) = N3.frac (-747969966023) 1099511627776 := root129_rdn_cert (-747969966023 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2758017224068090430096660234240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-747969966021 : Int)-1) * 2758017224068090430096660234240000 < (-1876209398116598520388026543768453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2489891817710133301024293725929471 rfl
  have hInt84 : (-1876209398116598520388026543768453 : Int) * 1099511627776 ≤ (-747969966021 : Int) * 2758017224068090430096660234240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268125406357957129072366508310528 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P05AtanValue.hi))) = N3.frac (-747969966021) 1099511627776 := root129_rup_cert (-747969966021 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082P05.g.lo = N3.frac (-747969966023) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-747969966023 : Int) * 1099511627776 = (-747969966023 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P05AtanValue.lo))) = q11EdgeS001G035082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082P05.g.hi = N3.frac (-747969966021) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-747969966021 : Int) * 1099511627776 = (-747969966021 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P05AtanValue.hi))) = q11EdgeS001G035082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082P05.l.lo = N3.frac (233280685343) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (233280685343 : Int) * 549755813888 = (233280685343 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.lo) = q11EdgeS001G035082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082P05.l.hi = N3.frac (466561370687) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (466561370687 : Int) * 1099511627776 = (466561370687 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P05LogValue.hi) = q11EdgeS001G035082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082P05.a.lo = N3.frac (1631816418411) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1631816418411 : Int) * 1099511627776 = (1631816418411 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G035082P05AtanValue.lo = q11EdgeS001G035082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082P05.a.hi = N3.frac (1631816418413) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1631816418413 : Int) * 1099511627776 = (1631816418413 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G035082P05AtanValue.hi = q11EdgeS001G035082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082P05_exact : edge (q11EdgeS001G035082X - pinnedEdge 5) q11EdgeS001G035082Y = q11EdgeS001G035082P05 := by
  rw [q11EdgeS001G035082P05U_exact]
  exact q11EdgeS001G035082P05AtU_exact

end Li2Lean.P0.Q11Data
end
