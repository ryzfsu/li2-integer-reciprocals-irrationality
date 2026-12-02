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
def q11EdgeS001G035082P01U : Rat := ((5074087241928048484727 : Rat) / 2508402052688407302500)
def q11EdgeS001G035082P01LogArgument : Rat := ((25856514349955181870227207126418080752264529 : Rat) / 6292080857931415284879474074135326506250000)
def q11EdgeS001G035082P01AtanArgument : Rat := ((5074087241928048484727 : Rat) / 331893072025000000000)
theorem q11EdgeS001G035082P01U_exact : q11EdgeS001G035082X - pinnedEdge 1 = q11EdgeS001G035082P01U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 32 - (12 : Int) * 5016804105376814605000) * (2508402052688407302500 : Int) = (5074087241928048484727 : Int) * 5016804105376814605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G035082X - pinnedEdge 1) = N3.frac (5074087241928048484727) (2508402052688407302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082P01U = N3.frac (5074087241928048484727) (2508402052688407302500) := rfl
  have hInt9 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5074087241928048484727 : Int) * 2508402052688407302500 = (5074087241928048484727 : Int) * 2508402052688407302500 := rfl
  have hBridge12 : (q11EdgeS001G035082X - pinnedEdge 1) = q11EdgeS001G035082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082P01LogArgument_exact : q11EdgeS001G035082P01U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082P01LogArgument := by
  have hBridge1 : q11EdgeS001G035082P01U = N3.frac (5074087241928048484727) (2508402052688407302500) := rfl
  have hInt2 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074087241928048484727 : Int) * (5074087241928048484727 : Int) * (6292080857931415284879474074135326506250000 : Int) = (25746361338696990032626582126418080752264529 : Int) * 2508402052688407302500 * 2508402052688407302500 := rfl
  have hBridge6 : (q11EdgeS001G035082P01U * q11EdgeS001G035082P01U) = N3.frac (25746361338696990032626582126418080752264529) (6292080857931415284879474074135326506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01U ^ 2) = (q11EdgeS001G035082P01U * q11EdgeS001G035082P01U) := pow_two q11EdgeS001G035082P01U
  have hBridge8 : (q11EdgeS001G035082P01U ^ 2) = N3.frac (25746361338696990032626582126418080752264529) (6292080857931415284879474074135326506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((25746361338696990032626582126418080752264529 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 6292080857931415284879474074135326506250000) * (6292080857931415284879474074135326506250000 : Int) = (25856514349955181870227207126418080752264529 : Int) * 6292080857931415284879474074135326506250000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082P01U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (25856514349955181870227207126418080752264529) (6292080857931415284879474074135326506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082P01LogArgument = N3.frac (25856514349955181870227207126418080752264529) (6292080857931415284879474074135326506250000) := rfl
  have hInt23 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25856514349955181870227207126418080752264529 : Int) * 6292080857931415284879474074135326506250000 = (25856514349955181870227207126418080752264529 : Int) * 6292080857931415284879474074135326506250000 := rfl
  have hBridge26 : ((q11EdgeS001G035082P01U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082P01AtanArgument_exact : q11EdgeS001G035082P01U / q11EdgeS001G035082Y = q11EdgeS001G035082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G035082P01U = N3.frac (5074087241928048484727) (2508402052688407302500) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (331893072025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5074087241928048484727 : Int) * 1003360821075362921 * (331893072025000000000 : Int) = (5074087241928048484727 : Int) * 2508402052688407302500 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082P01U / q11EdgeS001G035082Y) = N3.frac (5074087241928048484727) (331893072025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082P01AtanArgument = N3.frac (5074087241928048484727) (331893072025000000000) := rfl
  have hInt10 : (331893072025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (331893072025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074087241928048484727 : Int) * 331893072025000000000 = (5074087241928048484727 : Int) * 331893072025000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082P01U / q11EdgeS001G035082Y) = q11EdgeS001G035082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082P01LogK : Int := 2
def q11EdgeS001G035082P01LogDown : Rat := ((1129576161823 : Rat) / 1099511627776)
def q11EdgeS001G035082P01LogUp : Rat := ((35299255057 : Rat) / 34359738368)
def q11EdgeS001G035082P01LogY : Rat := ((30064534047 : Rat) / 2229087789599)
theorem q11EdgeS001G035082P01LogK_exact : logRed q11EdgeS001G035082P01LogArgument = q11EdgeS001G035082P01LogK := by
  have hBridge1 : q11EdgeS001G035082P01LogArgument = N3.frac (25856514349955181870227207126418080752264529) (6292080857931415284879474074135326506250000) := rfl
  have hInt2 : (6292080857931415284879474074135326506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2939225027973034564131152825202297499827569 : Int) * 25856514349955181870227207126418080752264529 + (-12078375314858450756078375170494333417698844 : Int) * 6292080857931415284879474074135326506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082P01LogArgument.num = (25856514349955181870227207126418080752264529 : Int) ∧ q11EdgeS001G035082P01LogArgument.den = (6292080857931415284879474074135326506250000 : Nat) := N3.canonical hInt2 (2939225027973034564131152825202297499827569) (-12078375314858450756078375170494333417698844) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25856514349955181870227207126418080752264529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25856514349955181870227207126418080752264529 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25856514349955181870227207126418080752264529 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6292080857931415284879474074135326506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6292080857931415284879474074135326506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6292080857931415284879474074135326506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25856514349955181870227207126418080752264529 : Int) * 1 * (25168323431725661139517896296541306025000000 : Int) = (25856514349955181870227207126418080752264529 : Int) * 6292080857931415284879474074135326506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082P01LogArgument / pow2z (2 : Int)) = N3.frac (25856514349955181870227207126418080752264529) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25856514349955181870227207126418080752264529 : Int) * 3 ≤ (4 : Int) * 25168323431725661139517896296541306025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23103750677037098947389963806910981843206413 rfl
  have hBridge42 : (q11EdgeS001G035082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt45 : (2 : Int) * 25168323431725661139517896296541306025000000 ≤ (25856514349955181870227207126418080752264529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27232896186414223331645828786171630206793587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G035082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G035082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25856514349955181870227207126418080752264529 : Int) - (Nat.log2 6292080857931415284879474074135326506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G035082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G035082P01LogDown_exact : rdn (q11EdgeS001G035082P01LogArgument / pow2z q11EdgeS001G035082P01LogK) = q11EdgeS001G035082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G035082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P01LogArgument = N3.frac (25856514349955181870227207126418080752264529) (6292080857931415284879474074135326506250000) := rfl
  have hInt10 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25856514349955181870227207126418080752264529 : Int) * 1 * (25168323431725661139517896296541306025000000 : Int) = (25856514349955181870227207126418080752264529 : Int) * 6292080857931415284879474074135326506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P01LogArgument / pow2z q11EdgeS001G035082P01LogK) = N3.frac (25856514349955181870227207126418080752264529) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25168323431725661139517896296541306025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1129576161823 : Int) * 25168323431725661139517896296541306025000000 ≤ (25856514349955181870227207126418080752264529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4176431305910691263776690541021995360957504 rfl
  have hInt18 : (25856514349955181870227207126418080752264529 : Int) * 1099511627776 < ((1129576161823 : Int)+1) * 25168323431725661139517896296541306025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20991892125814969875741205755519310664042495 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082P01LogArgument / pow2z q11EdgeS001G035082P01LogK)) = N3.frac (1129576161823) 1099511627776 := root129_rdn_cert (1129576161823 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P01LogDown = N3.frac (1129576161823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129576161823 : Int) * 1099511627776 = (1129576161823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082P01LogArgument / pow2z q11EdgeS001G035082P01LogK)) = q11EdgeS001G035082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P01LogUp_exact : rup (q11EdgeS001G035082P01LogArgument / pow2z q11EdgeS001G035082P01LogK) = q11EdgeS001G035082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G035082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P01LogArgument = N3.frac (25856514349955181870227207126418080752264529) (6292080857931415284879474074135326506250000) := rfl
  have hInt10 : (6292080857931415284879474074135326506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25856514349955181870227207126418080752264529 : Int) * 1 * (25168323431725661139517896296541306025000000 : Int) = (25856514349955181870227207126418080752264529 : Int) * 6292080857931415284879474074135326506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P01LogArgument / pow2z q11EdgeS001G035082P01LogK) = N3.frac (25856514349955181870227207126418080752264529) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25168323431725661139517896296541306025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1129576161824 : Int)-1) * 25168323431725661139517896296541306025000000 < (25856514349955181870227207126418080752264529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4176431305910691263776690541021995360957503 rfl
  have hInt18 : (25856514349955181870227207126418080752264529 : Int) * 1099511627776 ≤ (1129576161824 : Int) * 25168323431725661139517896296541306025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20991892125814969875741205755519310664042496 rfl
  have hBridge19 : (rup (q11EdgeS001G035082P01LogArgument / pow2z q11EdgeS001G035082P01LogK)) = N3.frac (1129576161824) 1099511627776 := root129_rup_cert (1129576161824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P01LogUp = N3.frac (35299255057) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129576161824 : Int) * 34359738368 = (35299255057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082P01LogArgument / pow2z q11EdgeS001G035082P01LogK)) = q11EdgeS001G035082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P01LogY_exact : logCoordinate q11EdgeS001G035082P01LogDown = q11EdgeS001G035082P01LogY := by
  have hBridge1 : q11EdgeS001G035082P01LogDown = N3.frac (1129576161823) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1129576161823 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (30064534047 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082P01LogDown - (1 : Rat)) = N3.frac (30064534047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1129576161823 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2229087789599 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082P01LogDown + (1 : Rat)) = N3.frac (2229087789599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30064534047 : Int) * 1099511627776 * (2229087789599 : Int) = (30064534047 : Int) * 1099511627776 * (2229087789599 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082P01LogDown - (1 : Rat)) / (q11EdgeS001G035082P01LogDown + (1 : Rat))) = N3.frac (30064534047) (2229087789599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082P01LogDown = ((q11EdgeS001G035082P01LogDown - (1 : Rat)) / (q11EdgeS001G035082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082P01LogDown = N3.frac (30064534047) (2229087789599) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt23 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30064534047 : Int) * 2229087789599 = (30064534047 : Int) * 2229087789599 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082P01LogDown = q11EdgeS001G035082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082P01LogH0 : Rat := ((1166161756169660288421067208664323851354854804586639058769927479908919047495452771873644709661284576079298403686372535157834252 : Rat) / 1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385)
def q11EdgeS001G035082P01LogH1 : Rat := ((234706716450631260379799938879008294861288790716318513037924232983263133223731659738133356788315549089 : Rat) / 704043296203929096390943837644035719679484994642455423006435554408095743764562322957314898968638497155)
def q11EdgeS001G035082P01LogH2 : Rat := ((9447354175533160881169941786264815299229249975697536328493142404393172704352 : Rat) / 47230633090975233567273918751122048201350030637982280157750512914788630024385)
def q11EdgeS001G035082P01LogH3 : Rat := ((271620677251672380658284334274006515650893952457655 : Rat) / 1901075727190661570045519075460575007445445362723277)
def q11EdgeS001G035082P01LogH4 : Rat := ((54665290997000081618172692 : Rat) / 491914405000196213565499299)
def q11EdgeS001G035082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P01LogP1 : Rat := ((903876207463222198209 : Rat) / 4968832373739355692580801)
def q11EdgeS001G035082P01LogP2 : Rat := ((816992198418097896245281031439578082807681 : Rat) / 24689295158320280130461286694293181914875913801601)
def q11EdgeS001G035082P01LogP3 : Rat := ((738459809833190648683698960293951073994950812027638823409643329 : Rat) / 122676969067468139135776412340576748574935144514239688721429903674775662401)
def q11EdgeS001G035082P01LogP4 : Rat := ((667476252276036642640022044851785786538704302428949689383723631683098454348032597761 : Rat) / 609561295414657226312505487137693263791761900123338028577000480007009301960660019876463115990163201)
def q11EdgeS001G035082P01LogP5 : Rat := ((603315903479028934374088325354959206609579107213700580663772296897380268097647906871835266396239111610049 : Rat) / 3028807898434847898541718809671116832068551061810390738083843685117365902009724862299105146832926304521759005898492869304001)
def q11EdgeS001G035082P01LogP6 : Rat := ((545322890738872096269307528318302451911243487179977855363878118127894268663786573966377913802746416197335744094531190994202241 : Rat) / 15049638739580534631046609253716787193962154775289679176094769233079693751291881320472216412062272450796574836063127610363232576750548774708325084801)
theorem q11EdgeS001G035082P01LogH6_exact : hsum (q11EdgeS001G035082P01LogY ^ 2) 6 0 = q11EdgeS001G035082P01LogH6 := by
  have hBridge1 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt2 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge6 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge8 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082P01LogH5_exact : hsum (q11EdgeS001G035082P01LogY ^ 2) 5 1 = q11EdgeS001G035082P01LogH5 := by
  have hBridge1 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt2 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge6 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge8 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (903876207463222198209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4968832373739355692580801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH6)) = q11EdgeS001G035082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P01LogY ^ 2) 5 0 q11EdgeS001G035082P01LogH6 q11EdgeS001G035082P01LogH5 q11EdgeS001G035082P01LogH6_exact hBridge32
theorem q11EdgeS001G035082P01LogH4_exact : hsum (q11EdgeS001G035082P01LogY ^ 2) 4 2 = q11EdgeS001G035082P01LogH4 := by
  have hBridge1 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt2 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge6 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge8 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P01LogH4 = N3.frac (54665290997000081618172692) (491914405000196213565499299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54657156111132912618388811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (903876207463222198209 : Int) * (1 : Int) * (54657156111132912618388811 : Int) = (903876207463222198209 : Int) * 4968832373739355692580801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH5) = N3.frac (903876207463222198209) (54657156111132912618388811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54657156111132912618388811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491914405000196213565499299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54657156111132912618388811 + (903876207463222198209 : Int) * 9) * (491914405000196213565499299 : Int) = (54665290997000081618172692 : Int) * 9 * 54657156111132912618388811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH5)) = N3.frac (54665290997000081618172692) (491914405000196213565499299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491914405000196213565499299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491914405000196213565499299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54665290997000081618172692 : Int) * 491914405000196213565499299 = (54665290997000081618172692 : Int) * 491914405000196213565499299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH5)) = q11EdgeS001G035082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P01LogY ^ 2) 4 1 q11EdgeS001G035082P01LogH5 q11EdgeS001G035082P01LogH4 q11EdgeS001G035082P01LogH5_exact hBridge32
theorem q11EdgeS001G035082P01LogH3_exact : hsum (q11EdgeS001G035082P01LogY ^ 2) 3 3 = q11EdgeS001G035082P01LogH3 := by
  have hBridge1 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt2 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge6 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge8 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P01LogH3 = N3.frac (271620677251672380658284334274006515650893952457655) (1901075727190661570045519075460575007445445362723277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P01LogH4 = N3.frac (54665290997000081618172692) (491914405000196213565499299) := rfl
  have hInt19 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491914405000196213565499299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271582246741523081435074153637225001063635051817611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (903876207463222198209 : Int) * (54665290997000081618172692 : Int) * (271582246741523081435074153637225001063635051817611 : Int) = (5490072878471317601454376683073512465557234292 : Int) * 4968832373739355692580801 * 491914405000196213565499299 := rfl
  have hBridge23 : ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH4) = N3.frac (5490072878471317601454376683073512465557234292) (271582246741523081435074153637225001063635051817611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271582246741523081435074153637225001063635051817611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1901075727190661570045519075460575007445445362723277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271582246741523081435074153637225001063635051817611 + (5490072878471317601454376683073512465557234292 : Int) * 7) * (1901075727190661570045519075460575007445445362723277 : Int) = (271620677251672380658284334274006515650893952457655 : Int) * 7 * 271582246741523081435074153637225001063635051817611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH4)) = N3.frac (271620677251672380658284334274006515650893952457655) (1901075727190661570045519075460575007445445362723277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1901075727190661570045519075460575007445445362723277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1901075727190661570045519075460575007445445362723277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271620677251672380658284334274006515650893952457655 : Int) * 1901075727190661570045519075460575007445445362723277 = (271620677251672380658284334274006515650893952457655 : Int) * 1901075727190661570045519075460575007445445362723277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH4)) = q11EdgeS001G035082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P01LogY ^ 2) 3 2 q11EdgeS001G035082P01LogH4 q11EdgeS001G035082P01LogH3 q11EdgeS001G035082P01LogH4_exact hBridge32
theorem q11EdgeS001G035082P01LogH2_exact : hsum (q11EdgeS001G035082P01LogY ^ 2) 2 4 = q11EdgeS001G035082P01LogH2 := by
  have hBridge1 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt2 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge6 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge8 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P01LogH2 = N3.frac (9447354175533160881169941786264815299229249975697536328493142404393172704352) (47230633090975233567273918751122048201350030637982280157750512914788630024385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P01LogH3 = N3.frac (271620677251672380658284334274006515650893952457655) (1901075727190661570045519075460575007445445362723277) := rfl
  have hInt19 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1901075727190661570045519075460575007445445362723277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9446126618195046713454783750224409640270006127596456031550102582957726004877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (903876207463222198209 : Int) * (271620677251672380658284334274006515650893952457655 : Int) * (9446126618195046713454783750224409640270006127596456031550102582957726004877 : Int) = (245511467622833543031607208081131791848769620216059388607964287089339895 : Int) * 4968832373739355692580801 * 1901075727190661570045519075460575007445445362723277 := rfl
  have hBridge23 : ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH3) = N3.frac (245511467622833543031607208081131791848769620216059388607964287089339895) (9446126618195046713454783750224409640270006127596456031550102582957726004877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9446126618195046713454783750224409640270006127596456031550102582957726004877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47230633090975233567273918751122048201350030637982280157750512914788630024385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9446126618195046713454783750224409640270006127596456031550102582957726004877 + (245511467622833543031607208081131791848769620216059388607964287089339895 : Int) * 5) * (47230633090975233567273918751122048201350030637982280157750512914788630024385 : Int) = (9447354175533160881169941786264815299229249975697536328493142404393172704352 : Int) * 5 * 9446126618195046713454783750224409640270006127596456031550102582957726004877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH3)) = N3.frac (9447354175533160881169941786264815299229249975697536328493142404393172704352) (47230633090975233567273918751122048201350030637982280157750512914788630024385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47230633090975233567273918751122048201350030637982280157750512914788630024385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47230633090975233567273918751122048201350030637982280157750512914788630024385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9447354175533160881169941786264815299229249975697536328493142404393172704352 : Int) * 47230633090975233567273918751122048201350030637982280157750512914788630024385 = (9447354175533160881169941786264815299229249975697536328493142404393172704352 : Int) * 47230633090975233567273918751122048201350030637982280157750512914788630024385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH3)) = q11EdgeS001G035082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P01LogY ^ 2) 2 3 q11EdgeS001G035082P01LogH3 q11EdgeS001G035082P01LogH2 q11EdgeS001G035082P01LogH3_exact hBridge32
theorem q11EdgeS001G035082P01LogH1_exact : hsum (q11EdgeS001G035082P01LogY ^ 2) 1 5 = q11EdgeS001G035082P01LogH1 := by
  have hBridge1 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt2 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge6 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge8 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P01LogH1 = N3.frac (234706716450631260379799938879008294861288790716318513037924232983263133223731659738133356788315549089) (704043296203929096390943837644035719679484994642455423006435554408095743764562322957314898968638497155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P01LogH2 = N3.frac (9447354175533160881169941786264815299229249975697536328493142404393172704352) (47230633090975233567273918751122048201350030637982280157750512914788630024385) := rfl
  have hInt19 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47230633090975233567273918751122048201350030637982280157750512914788630024385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234681098734643032130314612548011906559828331547485141002145184802698581254854107652438299656212832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (903876207463222198209 : Int) * (9447354175533160881169941786264815299229249975697536328493142404393172704352 : Int) * (234681098734643032130314612548011906559828331547485141002145184802698581254854107652438299656212832385 : Int) = (8539238662742749828442110332129433820153056277790678593016060188183989625850695231685710700905568 : Int) * 4968832373739355692580801 * 47230633090975233567273918751122048201350030637982280157750512914788630024385 := rfl
  have hBridge23 : ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH2) = N3.frac (8539238662742749828442110332129433820153056277790678593016060188183989625850695231685710700905568) (234681098734643032130314612548011906559828331547485141002145184802698581254854107652438299656212832385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (234681098734643032130314612548011906559828331547485141002145184802698581254854107652438299656212832385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (704043296203929096390943837644035719679484994642455423006435554408095743764562322957314898968638497155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 234681098734643032130314612548011906559828331547485141002145184802698581254854107652438299656212832385 + (8539238662742749828442110332129433820153056277790678593016060188183989625850695231685710700905568 : Int) * 3) * (704043296203929096390943837644035719679484994642455423006435554408095743764562322957314898968638497155 : Int) = (234706716450631260379799938879008294861288790716318513037924232983263133223731659738133356788315549089 : Int) * 3 * 234681098734643032130314612548011906559828331547485141002145184802698581254854107652438299656212832385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH2)) = N3.frac (234706716450631260379799938879008294861288790716318513037924232983263133223731659738133356788315549089) (704043296203929096390943837644035719679484994642455423006435554408095743764562322957314898968638497155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (704043296203929096390943837644035719679484994642455423006435554408095743764562322957314898968638497155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (704043296203929096390943837644035719679484994642455423006435554408095743764562322957314898968638497155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234706716450631260379799938879008294861288790716318513037924232983263133223731659738133356788315549089 : Int) * 704043296203929096390943837644035719679484994642455423006435554408095743764562322957314898968638497155 = (234706716450631260379799938879008294861288790716318513037924232983263133223731659738133356788315549089 : Int) * 704043296203929096390943837644035719679484994642455423006435554408095743764562322957314898968638497155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH2)) = q11EdgeS001G035082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P01LogY ^ 2) 1 4 q11EdgeS001G035082P01LogH2 q11EdgeS001G035082P01LogH1 q11EdgeS001G035082P01LogH2_exact hBridge32
theorem q11EdgeS001G035082P01LogH0_exact : hsum (q11EdgeS001G035082P01LogY ^ 2) 0 6 = q11EdgeS001G035082P01LogH0 := by
  have hBridge1 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt2 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge6 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge8 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P01LogH0 = N3.frac (1166161756169660288421067208664323851354854804586639058769927479908919047495452771873644709661284576079298403686372535157834252) (1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P01LogH1 = N3.frac (234706716450631260379799938879008294861288790716318513037924232983263133223731659738133356788315549089) (704043296203929096390943837644035719679484994642455423006435554408095743764562322957314898968638497155) := rfl
  have hInt19 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (704043296203929096390943837644035719679484994642455423006435554408095743764562322957314898968638497155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (903876207463222198209 : Int) * (234706716450631260379799938879008294861288790716318513037924232983263133223731659738133356788315549089 : Int) * (1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 : Int) = (70715272243847482505466940943871008462645789638624607647661138733175221708699888489228130607948838421186415452780475793867 : Int) * 4968832373739355692580801 * 704043296203929096390943837644035719679484994642455423006435554408095743764562322957314898968638497155 := rfl
  have hBridge23 : ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH1) = N3.frac (70715272243847482505466940943871008462645789638624607647661138733175221708699888489228130607948838421186415452780475793867) (1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 + (70715272243847482505466940943871008462645789638624607647661138733175221708699888489228130607948838421186415452780475793867 : Int) * 1) * (1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 : Int) = (1166161756169660288421067208664323851354854804586639058769927479908919047495452771873644709661284576079298403686372535157834252 : Int) * 1 * 1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH1)) = N3.frac (1166161756169660288421067208664323851354854804586639058769927479908919047495452771873644709661284576079298403686372535157834252) (1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1166161756169660288421067208664323851354854804586639058769927479908919047495452771873644709661284576079298403686372535157834252 : Int) * 1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 = (1166161756169660288421067208664323851354854804586639058769927479908919047495452771873644709661284576079298403686372535157834252 : Int) * 1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P01LogY ^ 2) * q11EdgeS001G035082P01LogH1)) = q11EdgeS001G035082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P01LogY ^ 2) 0 5 q11EdgeS001G035082P01LogH1 q11EdgeS001G035082P01LogH0 q11EdgeS001G035082P01LogH1_exact hBridge32
theorem q11EdgeS001G035082P01LogP0_exact : (q11EdgeS001G035082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P01LogP0 := by
  have hBridge1 : q11EdgeS001G035082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082P01LogP1_exact : (q11EdgeS001G035082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P01LogP1 := by
  have hBridge1 : q11EdgeS001G035082P01LogP1 = N3.frac (903876207463222198209) (4968832373739355692580801) := rfl
  have hBridge2 : q11EdgeS001G035082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt4 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge8 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge10 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (903876207463222198209 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 1 * 4968832373739355692580801 := rfl
  have hBridge15 : (q11EdgeS001G035082P01LogP0 * (q11EdgeS001G035082P01LogY ^ 2)) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (903876207463222198209 : Int) * 4968832373739355692580801 = (903876207463222198209 : Int) * 4968832373739355692580801 := rfl
  have hBridge19 : (q11EdgeS001G035082P01LogP0 * (q11EdgeS001G035082P01LogY ^ 2)) = q11EdgeS001G035082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P01LogY ^ 2) 0 q11EdgeS001G035082P01LogP0 q11EdgeS001G035082P01LogP1 q11EdgeS001G035082P01LogP0_exact hBridge19
theorem q11EdgeS001G035082P01LogP2_exact : (q11EdgeS001G035082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P01LogP2 := by
  have hBridge1 : q11EdgeS001G035082P01LogP2 = N3.frac (816992198418097896245281031439578082807681) (24689295158320280130461286694293181914875913801601) := rfl
  have hBridge2 : q11EdgeS001G035082P01LogP1 = N3.frac (903876207463222198209) (4968832373739355692580801) := rfl
  have hBridge3 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt4 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge8 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge10 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge9.trans hBridge8
  have hInt11 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24689295158320280130461286694293181914875913801601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (903876207463222198209 : Int) * (903876207463222198209 : Int) * (24689295158320280130461286694293181914875913801601 : Int) = (816992198418097896245281031439578082807681 : Int) * 4968832373739355692580801 * 4968832373739355692580801 := rfl
  have hBridge15 : (q11EdgeS001G035082P01LogP1 * (q11EdgeS001G035082P01LogY ^ 2)) = N3.frac (816992198418097896245281031439578082807681) (24689295158320280130461286694293181914875913801601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24689295158320280130461286694293181914875913801601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24689295158320280130461286694293181914875913801601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (816992198418097896245281031439578082807681 : Int) * 24689295158320280130461286694293181914875913801601 = (816992198418097896245281031439578082807681 : Int) * 24689295158320280130461286694293181914875913801601 := rfl
  have hBridge19 : (q11EdgeS001G035082P01LogP1 * (q11EdgeS001G035082P01LogY ^ 2)) = q11EdgeS001G035082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P01LogY ^ 2) 1 q11EdgeS001G035082P01LogP1 q11EdgeS001G035082P01LogP2 q11EdgeS001G035082P01LogP1_exact hBridge19
theorem q11EdgeS001G035082P01LogP3_exact : (q11EdgeS001G035082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P01LogP3 := by
  have hBridge1 : q11EdgeS001G035082P01LogP3 = N3.frac (738459809833190648683698960293951073994950812027638823409643329) (122676969067468139135776412340576748574935144514239688721429903674775662401) := rfl
  have hBridge2 : q11EdgeS001G035082P01LogP2 = N3.frac (816992198418097896245281031439578082807681) (24689295158320280130461286694293181914875913801601) := rfl
  have hBridge3 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt4 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge8 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge10 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge9.trans hBridge8
  have hInt11 : (24689295158320280130461286694293181914875913801601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122676969067468139135776412340576748574935144514239688721429903674775662401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (816992198418097896245281031439578082807681 : Int) * (903876207463222198209 : Int) * (122676969067468139135776412340576748574935144514239688721429903674775662401 : Int) = (738459809833190648683698960293951073994950812027638823409643329 : Int) * 24689295158320280130461286694293181914875913801601 * 4968832373739355692580801 := rfl
  have hBridge15 : (q11EdgeS001G035082P01LogP2 * (q11EdgeS001G035082P01LogY ^ 2)) = N3.frac (738459809833190648683698960293951073994950812027638823409643329) (122676969067468139135776412340576748574935144514239688721429903674775662401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122676969067468139135776412340576748574935144514239688721429903674775662401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122676969067468139135776412340576748574935144514239688721429903674775662401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (738459809833190648683698960293951073994950812027638823409643329 : Int) * 122676969067468139135776412340576748574935144514239688721429903674775662401 = (738459809833190648683698960293951073994950812027638823409643329 : Int) * 122676969067468139135776412340576748574935144514239688721429903674775662401 := rfl
  have hBridge19 : (q11EdgeS001G035082P01LogP2 * (q11EdgeS001G035082P01LogY ^ 2)) = q11EdgeS001G035082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P01LogY ^ 2) 2 q11EdgeS001G035082P01LogP2 q11EdgeS001G035082P01LogP3 q11EdgeS001G035082P01LogP2_exact hBridge19
theorem q11EdgeS001G035082P01LogP4_exact : (q11EdgeS001G035082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P01LogP4 := by
  have hBridge1 : q11EdgeS001G035082P01LogP4 = N3.frac (667476252276036642640022044851785786538704302428949689383723631683098454348032597761) (609561295414657226312505487137693263791761900123338028577000480007009301960660019876463115990163201) := rfl
  have hBridge2 : q11EdgeS001G035082P01LogP3 = N3.frac (738459809833190648683698960293951073994950812027638823409643329) (122676969067468139135776412340576748574935144514239688721429903674775662401) := rfl
  have hBridge3 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt4 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge8 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge10 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge9.trans hBridge8
  have hInt11 : (122676969067468139135776412340576748574935144514239688721429903674775662401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (609561295414657226312505487137693263791761900123338028577000480007009301960660019876463115990163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (738459809833190648683698960293951073994950812027638823409643329 : Int) * (903876207463222198209 : Int) * (609561295414657226312505487137693263791761900123338028577000480007009301960660019876463115990163201 : Int) = (667476252276036642640022044851785786538704302428949689383723631683098454348032597761 : Int) * 122676969067468139135776412340576748574935144514239688721429903674775662401 * 4968832373739355692580801 := rfl
  have hBridge15 : (q11EdgeS001G035082P01LogP3 * (q11EdgeS001G035082P01LogY ^ 2)) = N3.frac (667476252276036642640022044851785786538704302428949689383723631683098454348032597761) (609561295414657226312505487137693263791761900123338028577000480007009301960660019876463115990163201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (609561295414657226312505487137693263791761900123338028577000480007009301960660019876463115990163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (609561295414657226312505487137693263791761900123338028577000480007009301960660019876463115990163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (667476252276036642640022044851785786538704302428949689383723631683098454348032597761 : Int) * 609561295414657226312505487137693263791761900123338028577000480007009301960660019876463115990163201 = (667476252276036642640022044851785786538704302428949689383723631683098454348032597761 : Int) * 609561295414657226312505487137693263791761900123338028577000480007009301960660019876463115990163201 := rfl
  have hBridge19 : (q11EdgeS001G035082P01LogP3 * (q11EdgeS001G035082P01LogY ^ 2)) = q11EdgeS001G035082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P01LogY ^ 2) 3 q11EdgeS001G035082P01LogP3 q11EdgeS001G035082P01LogP4 q11EdgeS001G035082P01LogP3_exact hBridge19
theorem q11EdgeS001G035082P01LogP5_exact : (q11EdgeS001G035082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P01LogP5 := by
  have hBridge1 : q11EdgeS001G035082P01LogP5 = N3.frac (603315903479028934374088325354959206609579107213700580663772296897380268097647906871835266396239111610049) (3028807898434847898541718809671116832068551061810390738083843685117365902009724862299105146832926304521759005898492869304001) := rfl
  have hBridge2 : q11EdgeS001G035082P01LogP4 = N3.frac (667476252276036642640022044851785786538704302428949689383723631683098454348032597761) (609561295414657226312505487137693263791761900123338028577000480007009301960660019876463115990163201) := rfl
  have hBridge3 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt4 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge8 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge10 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge9.trans hBridge8
  have hInt11 : (609561295414657226312505487137693263791761900123338028577000480007009301960660019876463115990163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3028807898434847898541718809671116832068551061810390738083843685117365902009724862299105146832926304521759005898492869304001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (667476252276036642640022044851785786538704302428949689383723631683098454348032597761 : Int) * (903876207463222198209 : Int) * (3028807898434847898541718809671116832068551061810390738083843685117365902009724862299105146832926304521759005898492869304001 : Int) = (603315903479028934374088325354959206609579107213700580663772296897380268097647906871835266396239111610049 : Int) * 609561295414657226312505487137693263791761900123338028577000480007009301960660019876463115990163201 * 4968832373739355692580801 := rfl
  have hBridge15 : (q11EdgeS001G035082P01LogP4 * (q11EdgeS001G035082P01LogY ^ 2)) = N3.frac (603315903479028934374088325354959206609579107213700580663772296897380268097647906871835266396239111610049) (3028807898434847898541718809671116832068551061810390738083843685117365902009724862299105146832926304521759005898492869304001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3028807898434847898541718809671116832068551061810390738083843685117365902009724862299105146832926304521759005898492869304001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3028807898434847898541718809671116832068551061810390738083843685117365902009724862299105146832926304521759005898492869304001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (603315903479028934374088325354959206609579107213700580663772296897380268097647906871835266396239111610049 : Int) * 3028807898434847898541718809671116832068551061810390738083843685117365902009724862299105146832926304521759005898492869304001 = (603315903479028934374088325354959206609579107213700580663772296897380268097647906871835266396239111610049 : Int) * 3028807898434847898541718809671116832068551061810390738083843685117365902009724862299105146832926304521759005898492869304001 := rfl
  have hBridge19 : (q11EdgeS001G035082P01LogP4 * (q11EdgeS001G035082P01LogY ^ 2)) = q11EdgeS001G035082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P01LogY ^ 2) 4 q11EdgeS001G035082P01LogP4 q11EdgeS001G035082P01LogP5 q11EdgeS001G035082P01LogP4_exact hBridge19
theorem q11EdgeS001G035082P01LogP6_exact : (q11EdgeS001G035082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P01LogP6 := by
  have hBridge1 : q11EdgeS001G035082P01LogP6 = N3.frac (545322890738872096269307528318302451911243487179977855363878118127894268663786573966377913802746416197335744094531190994202241) (15049638739580534631046609253716787193962154775289679176094769233079693751291881320472216412062272450796574836063127610363232576750548774708325084801) := rfl
  have hBridge2 : q11EdgeS001G035082P01LogP5 = N3.frac (603315903479028934374088325354959206609579107213700580663772296897380268097647906871835266396239111610049) (3028807898434847898541718809671116832068551061810390738083843685117365902009724862299105146832926304521759005898492869304001) := rfl
  have hBridge3 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hInt4 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge8 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge10 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge9.trans hBridge8
  have hInt11 : (3028807898434847898541718809671116832068551061810390738083843685117365902009724862299105146832926304521759005898492869304001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15049638739580534631046609253716787193962154775289679176094769233079693751291881320472216412062272450796574836063127610363232576750548774708325084801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (603315903479028934374088325354959206609579107213700580663772296897380268097647906871835266396239111610049 : Int) * (903876207463222198209 : Int) * (15049638739580534631046609253716787193962154775289679176094769233079693751291881320472216412062272450796574836063127610363232576750548774708325084801 : Int) = (545322890738872096269307528318302451911243487179977855363878118127894268663786573966377913802746416197335744094531190994202241 : Int) * 3028807898434847898541718809671116832068551061810390738083843685117365902009724862299105146832926304521759005898492869304001 * 4968832373739355692580801 := rfl
  have hBridge15 : (q11EdgeS001G035082P01LogP5 * (q11EdgeS001G035082P01LogY ^ 2)) = N3.frac (545322890738872096269307528318302451911243487179977855363878118127894268663786573966377913802746416197335744094531190994202241) (15049638739580534631046609253716787193962154775289679176094769233079693751291881320472216412062272450796574836063127610363232576750548774708325084801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15049638739580534631046609253716787193962154775289679176094769233079693751291881320472216412062272450796574836063127610363232576750548774708325084801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15049638739580534631046609253716787193962154775289679176094769233079693751291881320472216412062272450796574836063127610363232576750548774708325084801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (545322890738872096269307528318302451911243487179977855363878118127894268663786573966377913802746416197335744094531190994202241 : Int) * 15049638739580534631046609253716787193962154775289679176094769233079693751291881320472216412062272450796574836063127610363232576750548774708325084801 = (545322890738872096269307528318302451911243487179977855363878118127894268663786573966377913802746416197335744094531190994202241 : Int) * 15049638739580534631046609253716787193962154775289679176094769233079693751291881320472216412062272450796574836063127610363232576750548774708325084801 := rfl
  have hBridge19 : (q11EdgeS001G035082P01LogP5 * (q11EdgeS001G035082P01LogY ^ 2)) = q11EdgeS001G035082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P01LogY ^ 2) 5 q11EdgeS001G035082P01LogP5 q11EdgeS001G035082P01LogP6 q11EdgeS001G035082P01LogP5_exact hBridge19
def q11EdgeS001G035082P01LogPositive : QI := ⟨((1553907610707 : Rat) / 1099511627776), ((1553907610709 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082P01LogPositive_exact : logPos q11EdgeS001G035082P01LogArgument q11EdgeS001G035082P01LogK = q11EdgeS001G035082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082P01LogArgument q11EdgeS001G035082P01LogK q11EdgeS001G035082P01LogDown q11EdgeS001G035082P01LogUp q11EdgeS001G035082P01LogY q11EdgeS001G035082P01LogH0 q11EdgeS001G035082P01LogP6 q11EdgeS001G035082P01LogPositive
    q11EdgeS001G035082P01LogDown_exact q11EdgeS001G035082P01LogUp_exact q11EdgeS001G035082P01LogY_exact q11EdgeS001G035082P01LogH0_exact q11EdgeS001G035082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P01LogDown = N3.frac (1129576161823) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G035082P01LogUp = N3.frac (35299255057) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G035082P01LogY = N3.frac (30064534047) (2229087789599) := rfl
  have hBridge7 : q11EdgeS001G035082P01LogH0 = N3.frac (1166161756169660288421067208664323851354854804586639058769927479908919047495452771873644709661284576079298403686372535157834252) (1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385) := rfl
  have hBridge8 : q11EdgeS001G035082P01LogP6 = N3.frac (545322890738872096269307528318302451911243487179977855363878118127894268663786573966377913802746416197335744094531190994202241) (15049638739580534631046609253716787193962154775289679176094769233079693751291881320472216412062272450796574836063127610363232576750548774708325084801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1129576161823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129576161822 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2229087789599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2229087789598 rfl
  have hInt15 : (0 : Int) * 2229087789599 ≤ (30064534047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30064534047 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G035082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30064534047 : Int) * (1166161756169660288421067208664323851354854804586639058769927479908919047495452771873644709661284576079298403686372535157834252 : Int) * (2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615 : Int) = (35060109822672064049659014966963817823292199351236541743688518659442605162393849937675715355593119975292028629501697393178412388036777844 : Int) * 2229087789599 * 1166091040897416440938561741723379980346392158797000434162279818770185872273744071985155481530676627240877217270919754682040385 := rfl
  have hBridge21 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogH0) = N3.frac (35060109822672064049659014966963817823292199351236541743688518659442605162393849937675715355593119975292028629501697393178412388036777844) (2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (35060109822672064049659014966963817823292199351236541743688518659442605162393849937675715355593119975292028629501697393178412388036777844 : Int) * (2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615 : Int) = (70120219645344128099318029933927635646584398702473083487377037318885210324787699875351430711186239950584057259003394786356824776073555688 : Int) * 1 * 2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogH0)) = N3.frac (70120219645344128099318029933927635646584398702473083487377037318885210324787699875351430711186239950584057259003394786356824776073555688) (2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15049638739580534631046609253716787193962154775289679176094769233079693751291881320472216412062272450796574836063127610363232576750548774708325084801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33546965952275054333166357221311412141348969266909593499558948630711606975479072183325650228856261458487049488120142916211245030009229886224818199222585320784799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30064534047 : Int) * (545322890738872096269307528318302451911243487179977855363878118127894268663786573966377913802746416197335744094531190994202241 : Int) * (33546965952275054333166357221311412141348969266909593499558948630711606975479072183325650228856261458487049488120142916211245030009229886224818199222585320784799 : Int) = (16394878615227281124666857866239020718729160042429452249293355256414365140658576648953652622791500871872032749020112178148653054148199327 : Int) * 2229087789599 * 15049638739580534631046609253716787193962154775289679176094769233079693751291881320472216412062272450796574836063127610363232576750548774708325084801 := rfl
  have hBridge31 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogP6) = N3.frac (16394878615227281124666857866239020718729160042429452249293355256414365140658576648953652622791500871872032749020112178148653054148199327) (33546965952275054333166357221311412141348969266909593499558948630711606975479072183325650228856261458487049488120142916211245030009229886224818199222585320784799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2229087789599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30064534047 : Int) * (30064534047 : Int) * (4968832373739355692580801 : Int) = (903876207463222198209 : Int) * 2229087789599 * 2229087789599 := rfl
  have hBridge36 : (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) = N3.frac (903876207463222198209) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G035082P01LogY ^ 2) = (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogY) := pow_two q11EdgeS001G035082P01LogY
  have hBridge38 : (q11EdgeS001G035082P01LogY ^ 2) = N3.frac (903876207463222198209) (4968832373739355692580801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4968832373739355692580801 - (903876207463222198209 : Int) * 1) * (4968832373739355692580801 : Int) = (4967928497531892470382592 : Int) * 1 * 4968832373739355692580801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G035082P01LogY ^ 2)) = N3.frac (4967928497531892470382592) (4968832373739355692580801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33546965952275054333166357221311412141348969266909593499558948630711606975479072183325650228856261458487049488120142916211245030009229886224818199222585320784799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4968832373739355692580801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33540863451309818350226626524514731244006017916948687978623130077506530829348403817655496636721608981656189408720470133639980748783243162289451775984170705092608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4967928497531892470382592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (16394878615227281124666857866239020718729160042429452249293355256414365140658576648953652622791500871872032749020112178148653054148199327 : Int) * 4968832373739355692580801 * (33540863451309818350226626524514731244006017916948687978623130077506530829348403817655496636721608981656189408720470133639980748783243162289451775984170705092608 : Int) = (16394878615227281124666857866239020718729160042429452249293355256414365140658576648953652622791500871872032749020112178148653054148199327 : Int) * 33546965952275054333166357221311412141348969266909593499558948630711606975479072183325650228856261458487049488120142916211245030009229886224818199222585320784799 * (4967928497531892470382592 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogP6) / ((1 : Rat) - (q11EdgeS001G035082P01LogY ^ 2))) = N3.frac (16394878615227281124666857866239020718729160042429452249293355256414365140658576648953652622791500871872032749020112178148653054148199327) (33540863451309818350226626524514731244006017916948687978623130077506530829348403817655496636721608981656189408720470133639980748783243162289451775984170705092608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33540863451309818350226626524514731244006017916948687978623130077506530829348403817655496636721608981656189408720470133639980748783243162289451775984170705092608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16770431725654909175113313262257365622003008958474343989311565038753265414674201908827748318360804490828094704360235066819990374391621581144725887992085352546304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (16394878615227281124666857866239020718729160042429452249293355256414365140658576648953652622791500871872032749020112178148653054148199327 : Int) * (16770431725654909175113313262257365622003008958474343989311565038753265414674201908827748318360804490828094704360235066819990374391621581144725887992085352546304 : Int) = (16394878615227281124666857866239020718729160042429452249293355256414365140658576648953652622791500871872032749020112178148653054148199327 : Int) * 1 * 33540863451309818350226626524514731244006017916948687978623130077506530829348403817655496636721608981656189408720470133639980748783243162289451775984170705092608 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogP6) / ((1 : Rat) - (q11EdgeS001G035082P01LogY ^ 2)))) = N3.frac (16394878615227281124666857866239020718729160042429452249293355256414365140658576648953652622791500871872032749020112178148653054148199327) (16770431725654909175113313262257365622003008958474343989311565038753265414674201908827748318360804490828094704360235066819990374391621581144725887992085352546304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G035082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G035082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G035082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G035082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((35299255057 : Int) * 1099511627776 - (1129576161823 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G035082P01LogUp - q11EdgeS001G035082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1129576161823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129576161823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1129576161823 : Int) = (1 : Int) * 1099511627776 * (1129576161823 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G035082P01LogUp - q11EdgeS001G035082P01LogDown) / q11EdgeS001G035082P01LogDown) = N3.frac (1) (1129576161823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16770431725654909175113313262257365622003008958474343989311565038753265414674201908827748318360804490828094704360235066819990374391621581144725887992085352546304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((70120219645344128099318029933927635646584398702473083487377037318885210324787699875351430711186239950584057259003394786356824776073555688 : Int) * 16770431725654909175113313262257365622003008958474343989311565038753265414674201908827748318360804490828094704360235066819990374391621581144725887992085352546304 - (16394878615227281124666857866239020718729160042429452249293355256414365140658576648953652622791500871872032749020112178148653054148199327 : Int) * 2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615) * (6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040 : Int) = (174176118714650372103569955243709288086449326091435958326534161889841705062273035715161021879782665645241937957173061698249278088205898116879628607224354532150753 : Int) * 2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615 * 16770431725654909175113313262257365622003008958474343989311565038753265414674201908827748318360804490828094704360235066819990374391621581144725887992085352546304 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogP6) / ((1 : Rat) - (q11EdgeS001G035082P01LogY ^ 2))))) = N3.frac (174176118714650372103569955243709288086449326091435958326534161889841705062273035715161021879782665645241937957173061698249278088205898116879628607224354532150753) (6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G035082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (615750905454362872354376373860272003600231022740614169682021383277893751587826512803905782944575283905870100133770990440911893285825186609336802184767995904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((174176118714650372103569955243709288086449326091435958326534161889841705062273035715161021879782665645241937957173061698249278088205898116879628607224354532150753 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040) * (615750905454362872354376373860272003600231022740614169682021383277893751587826512803905782944575283905870100133770990440911893285825186609336802184767995904000000000000000000000 : Int) = (870222737180798953997438578655109850821073757903176080342571149144078684297674588958560094305481873730792639300148176044256935085288974503315921479084379040116301922133156396561 : Int) * 6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogP6) / ((1 : Rat) - (q11EdgeS001G035082P01LogY ^ 2))))) + ((q11EdgeS001G035082P01LogK : Rat) * L2.lo)) = N3.frac (870222737180798953997438578655109850821073757903176080342571149144078684297674588958560094305481873730792639300148176044256935085288974503315921479084379040116301922133156396561) (615750905454362872354376373860272003600231022740614169682021383277893751587826512803905782944575283905870100133770990440911893285825186609336802184767995904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16770431725654909175113313262257365622003008958474343989311565038753265414674201908827748318360804490828094704360235066819990374391621581144725887992085352546304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((70120219645344128099318029933927635646584398702473083487377037318885210324787699875351430711186239950584057259003394786356824776073555688 : Int) * 16770431725654909175113313262257365622003008958474343989311565038753265414674201908827748318360804490828094704360235066819990374391621581144725887992085352546304 + (16394878615227281124666857866239020718729160042429452249293355256414365140658576648953652622791500871872032749020112178148653054148199327 : Int) * 2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615) * (6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040 : Int) = (174176118714650372103582579300243013092915319571992962372487583343074375740504991598708460940940972749261632269692611153920619553422643603256803070076048645632543 : Int) * 2599319300825219123641540125820356613289507359607231500738239648484959936589057913665219772265554432127219466384192583105892732862900955615 * 16770431725654909175113313262257365622003008958474343989311565038753265414674201908827748318360804490828094704360235066819990374391621581144725887992085352546304 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogP6) / ((1 : Rat) - (q11EdgeS001G035082P01LogY ^ 2))))) = N3.frac (174176118714650372103582579300243013092915319571992962372487583343074375740504991598708460940940972749261632269692611153920619553422643603256803070076048645632543) (6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1129576161823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((174176118714650372103582579300243013092915319571992962372487583343074375740504991598708460940940972749261632269692611153920619553422643603256803070076048645632543 : Int) * 1129576161823 + (1 : Int) * 6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040) * (6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040 : Int) = (174176118720366335694702401097657001069860039866462467954293341141869506183693952302974822556629733281502591815699271925522374953515096156232277786775477799957023 : Int) * 6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040 * 1129576161823 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogP6) / ((1 : Rat) - (q11EdgeS001G035082P01LogY ^ 2))))) + ((q11EdgeS001G035082P01LogUp - q11EdgeS001G035082P01LogDown) / q11EdgeS001G035082P01LogDown)) = N3.frac (174176118720366335694702401097657001069860039866462467954293341141869506183693952302974822556629733281502591815699271925522374953515096156232277786775477799957023) (6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G035082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (615750905454362872354376373860272003600231022740614169682021383277893751587826512803905782944575283905870100133770990440911893285825186609336802184767995904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((174176118720366335694702401097657001069860039866462467954293341141869506183693952302974822556629733281502591815699271925522374953515096156232277786775477799957023 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040) * (615750905454362872354376373860272003600231022740614169682021383277893751587826512803905782944575283905870100133770990440911893285825186609336802184767995904000000000000000000000 : Int) = (870222737181344070765707705383425394286520989671494703041994128131777529778897773703171244574622708835359024575384690105727990095862035401219749314914368653199922845533454107119 : Int) * 6456616214377140032418625605969085764471158449012622435884952539920007184649567734898683102568909728968816461178690500725696294140774308740719466876952860730327040 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogP6) / ((1 : Rat) - (q11EdgeS001G035082P01LogY ^ 2))))) + ((q11EdgeS001G035082P01LogUp - q11EdgeS001G035082P01LogDown) / q11EdgeS001G035082P01LogDown)) + ((q11EdgeS001G035082P01LogK : Rat) * L2.hi)) = N3.frac (870222737181344070765707705383425394286520989671494703041994128131777529778897773703171244574622708835359024575384690105727990095862035401219749314914368653199922845533454107119) (615750905454362872354376373860272003600231022740614169682021383277893751587826512803905782944575283905870100133770990440911893285825186609336802184767995904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (615750905454362872354376373860272003600231022740614169682021383277893751587826512803905782944575283905870100133770990440911893285825186609336802184767995904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1553907610707 : Int) * 615750905454362872354376373860272003600231022740614169682021383277893751587826512803905782944575283905870100133770990440911893285825186609336802184767995904000000000000000000000 ≤ (870222737180798953997438578655109850821073757903176080342571149144078684297674588958560094305481873730792639300148176044256935085288974503315921479084379040116301922133156396561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85629912763218851433801592812647136191729277469234281065859982716514659033147505991312764749510860846229642472014753926474592489689034268733072147048986630104391803571678478336 rfl
  have hInt114 : (870222737180798953997438578655109850821073757903176080342571149144078684297674588958560094305481873730792639300148176044256935085288974503315921479084379040116301922133156396561 : Int) * 1099511627776 < ((1553907610707 : Int)+1) * 615750905454362872354376373860272003600231022740614169682021383277893751587826512803905782944575283905870100133770990440911893285825186609336802184767995904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530120992691144020920574781047624867408501745271379888616161400561379092554679006812593018195064423059640457661756236514437300796136152340603730037719009273895608196428321521663 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogP6) / ((1 : Rat) - (q11EdgeS001G035082P01LogY ^ 2))))) + ((q11EdgeS001G035082P01LogK : Rat) * L2.lo))) = N3.frac (1553907610707) 1099511627776 := root129_rdn_cert (1553907610707 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (615750905454362872354376373860272003600231022740614169682021383277893751587826512803905782944575283905870100133770990440911893285825186609336802184767995904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1553907610709 : Int)-1) * 615750905454362872354376373860272003600231022740614169682021383277893751587826512803905782944575283905870100133770990440911893285825186609336802184767995904000000000000000000000 < (870222737181344070765707705383425394286520989671494703041994128131777529778897773703171244574622708835359024575384690105727990095862035401219749314914368653199922845533454107119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69241232516436094175677725208340946008646005585562914087640874974226809543497669770187088618725021568016901458196383268789777632877737734087445441025459018097936382204359737343 rfl
  have hInt118 : (870222737181344070765707705383425394286520989671494703041994128131777529778897773703171244574622708835359024575384690105727990095862035401219749314914368653199922845533454107119 : Int) * 1099511627776 ≤ (1553907610709 : Int) * 615750905454362872354376373860272003600231022740614169682021383277893751587826512803905782944575283905870100133770990440911893285825186609336802184767995904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546509672937926778178698648651931057591585017155051255594380508303666942044328843033718694325850262337853198675574607172122115652947448875249356743742536885902063617795640262656 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogP6) / ((1 : Rat) - (q11EdgeS001G035082P01LogY ^ 2))))) + ((q11EdgeS001G035082P01LogUp - q11EdgeS001G035082P01LogDown) / q11EdgeS001G035082P01LogDown)) + ((q11EdgeS001G035082P01LogK : Rat) * L2.hi))) = N3.frac (1553907610709) 1099511627776 := root129_rup_cert (1553907610709 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G035082P01LogPositive.lo = N3.frac (1553907610707) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G035082P01LogPositive.hi = N3.frac (1553907610709) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1553907610707 : Int) * 1099511627776 = (1553907610707 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogP6) / ((1 : Rat) - (q11EdgeS001G035082P01LogY ^ 2))))) + ((q11EdgeS001G035082P01LogK : Rat) * L2.lo))) = q11EdgeS001G035082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1553907610709 : Int) * 1099511627776 = (1553907610709 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P01LogY * q11EdgeS001G035082P01LogP6) / ((1 : Rat) - (q11EdgeS001G035082P01LogY ^ 2))))) + ((q11EdgeS001G035082P01LogUp - q11EdgeS001G035082P01LogDown) / q11EdgeS001G035082P01LogDown)) + ((q11EdgeS001G035082P01LogK : Rat) * L2.hi))) = q11EdgeS001G035082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G035082P01LogValue : QI := ⟨((1553907610707 : Rat) / 1099511627776), ((1553907610709 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082P01LogValue_exact : logI q11EdgeS001G035082P01LogArgument = q11EdgeS001G035082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082P01LogArgument q11EdgeS001G035082P01LogK q11EdgeS001G035082P01LogPositive q11EdgeS001G035082P01LogValue q11EdgeS001G035082P01LogK_exact q11EdgeS001G035082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P01LogArgument = N3.frac (25856514349955181870227207126418080752264529) (6292080857931415284879474074135326506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6292080857931415284879474074135326506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6292080857931415284879474074135326506249999 rfl
  have hInt7 : (0 : Int) * 6292080857931415284879474074135326506250000 < (25856514349955181870227207126418080752264529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25856514349955181870227207126418080752264528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P01LogPositive.lo = N3.frac (1553907610707) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G035082P01LogPositive.hi = N3.frac (1553907610709) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G035082P01LogValue.lo = N3.frac (1553907610707) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G035082P01LogValue.hi = N3.frac (1553907610709) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1553907610707 : Int) * 1099511627776 = (1553907610707 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G035082P01LogPositive.lo = q11EdgeS001G035082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1553907610709 : Int) * 1099511627776 = (1553907610709 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G035082P01LogPositive.hi = q11EdgeS001G035082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082P01AtanMagnitude : Rat := ((5074087241928048484727 : Rat) / 331893072025000000000)
def q11EdgeS001G035082P01AtanReduced : Rat := ((331893072025000000000 : Rat) / 5074087241928048484727)
def q11EdgeS001G035082P01AtanRatio : Rat := ((331893072025000000000 : Rat) / 5074087241928048484727)
def q11EdgeS001G035082P01AtanDown : Rat := ((35959205515 : Rat) / 549755813888)
def q11EdgeS001G035082P01AtanUp : Rat := ((71918411031 : Rat) / 1099511627776)
def q11EdgeS001G035082P01AtanIndex : Nat := 0
theorem q11EdgeS001G035082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082P01AtanArgument = q11EdgeS001G035082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082P01AtanArgument = N3.frac (5074087241928048484727) (331893072025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (331893072025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331893072024999999999 rfl
  have hInt5 : (0 : Int) * 331893072025000000000 ≤ (5074087241928048484727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5074087241928048484727 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082P01AtanMagnitude = N3.frac (5074087241928048484727) (331893072025000000000) := rfl
  have hInt8 : (331893072025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (331893072025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074087241928048484727 : Int) * 331893072025000000000 = (5074087241928048484727 : Int) * 331893072025000000000 := rfl
  have hBridge11 : q11EdgeS001G035082P01AtanArgument = q11EdgeS001G035082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082P01AtanMagnitude = q11EdgeS001G035082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G035082P01AtanMagnitude = N3.frac (5074087241928048484727) (331893072025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (331893072025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331893072024999999999 rfl
  have hInt5 : (1 : Int) * 331893072025000000000 < (5074087241928048484727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4742194169903048484726 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (331893072025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5074087241928048484727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074087241928048484727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 331893072025000000000 * (5074087241928048484727 : Int) = (331893072025000000000 : Int) * 1 * (5074087241928048484727 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082P01AtanMagnitude) = N3.frac (331893072025000000000) (5074087241928048484727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082P01AtanReduced = N3.frac (331893072025000000000) (5074087241928048484727) := rfl
  have hInt14 : (5074087241928048484727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5074087241928048484727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (331893072025000000000 : Int) * 5074087241928048484727 = (331893072025000000000 : Int) * 5074087241928048484727 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082P01AtanMagnitude) = q11EdgeS001G035082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082P01AtanIndex_exact : atIdx q11EdgeS001G035082P01AtanReduced = q11EdgeS001G035082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G035082P01AtanReduced = N3.frac (331893072025000000000) (5074087241928048484727) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5074087241928048484727 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5074087241928048484726 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (331893072025000000000 : Int) * 8 < (1 : Int) * 5074087241928048484727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2418942665728048484726 rfl
  have hBridge13 : q11EdgeS001G035082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082P01AtanIndex]
theorem q11EdgeS001G035082P01AtanRatio_exact : (q11EdgeS001G035082P01AtanReduced - (q11EdgeS001G035082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082P01AtanReduced * ((q11EdgeS001G035082P01AtanIndex : Rat) / 4)) = q11EdgeS001G035082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G035082P01AtanReduced = N3.frac (331893072025000000000) (5074087241928048484727) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5074087241928048484727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5074087241928048484727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((331893072025000000000 : Int) * 1 - (0 : Int) * 5074087241928048484727) * (5074087241928048484727 : Int) = (331893072025000000000 : Int) * 5074087241928048484727 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082P01AtanReduced - ((q11EdgeS001G035082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (331893072025000000000) (5074087241928048484727) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5074087241928048484727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (331893072025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5074087241928048484727 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082P01AtanReduced * ((q11EdgeS001G035082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082P01AtanReduced * ((q11EdgeS001G035082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5074087241928048484727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5074087241928048484727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (331893072025000000000 : Int) * 1 * (5074087241928048484727 : Int) = (331893072025000000000 : Int) * 5074087241928048484727 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P01AtanReduced - ((q11EdgeS001G035082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P01AtanReduced * ((q11EdgeS001G035082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (331893072025000000000) (5074087241928048484727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082P01AtanRatio = N3.frac (331893072025000000000) (5074087241928048484727) := rfl
  have hInt35 : (5074087241928048484727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5074087241928048484727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (331893072025000000000 : Int) * 5074087241928048484727 = (331893072025000000000 : Int) * 5074087241928048484727 := rfl
  have hBridge38 : ((q11EdgeS001G035082P01AtanReduced - ((q11EdgeS001G035082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P01AtanReduced * ((q11EdgeS001G035082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082P01AtanDown_exact : rdn q11EdgeS001G035082P01AtanRatio = q11EdgeS001G035082P01AtanDown := by
  have hBridge1 : q11EdgeS001G035082P01AtanRatio = N3.frac (331893072025000000000) (5074087241928048484727) := rfl
  have hInt2 : 0 < (5074087241928048484727 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71918411030 : Int) * 5074087241928048484727 ≤ (331893072025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2724517956034936661190 rfl
  have hInt4 : (331893072025000000000 : Int) * 1099511627776 < ((71918411030 : Int)+1) * 5074087241928048484727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2349569285893111823536 rfl
  have hBridge5 : (rdn q11EdgeS001G035082P01AtanRatio) = N3.frac (71918411030) 1099511627776 := root129_rdn_cert (71918411030 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71918411030 : Int) * 549755813888 = (35959205515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082P01AtanRatio) = q11EdgeS001G035082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082P01AtanUp_exact : rup q11EdgeS001G035082P01AtanRatio = q11EdgeS001G035082P01AtanUp := by
  have hBridge1 : q11EdgeS001G035082P01AtanRatio = N3.frac (331893072025000000000) (5074087241928048484727) := rfl
  have hInt2 : 0 < (5074087241928048484727 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71918411031 : Int)-1) * 5074087241928048484727 < (331893072025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2724517956034936661189 rfl
  have hInt4 : (331893072025000000000 : Int) * 1099511627776 ≤ (71918411031 : Int) * 5074087241928048484727 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2349569285893111823537 rfl
  have hBridge5 : (rup q11EdgeS001G035082P01AtanRatio) = N3.frac (71918411031) 1099511627776 := root129_rup_cert (71918411031 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P01AtanUp = N3.frac (71918411031) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71918411031 : Int) * 1099511627776 = (71918411031 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082P01AtanRatio) = q11EdgeS001G035082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082P01AtanH0 : Rat := ((1745071911618867180188350710770837953056198483730362214718656466423495228154380131308136122013945058348515412580383823257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G035082P01AtanH1 : Rat := ((1922461932933508084197029729234828113425865837168119470650802410140692977047394879008676603404511 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G035082P01AtanH2 : Rat := ((19073368569367233538742859884111405236021121241991800566976353182950954637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G035082P01AtanH3 : Rat := ((9013054751961258489380880356052515003022888404239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G035082P01AtanH4 : Rat := ((3312908423788800172704959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G035082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P01AtanP1 : Rat := ((1293064461270006415225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G035082P01AtanP2 : Rat := ((1672015700999491920611817101712655111800625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G035082P01AtanP3 : Rat := ((2162024081647900147226562333887403583426153119842183351164515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G035082P01AtanP4 : Rat := ((2795636504388822367571207698552411370965354597555916047437255863351811318129750390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G035082P01AtanP5 : Rat := ((3614938210454296519970383468874923370257646308416395543797751122723684059225880243936851032521699697265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G035082P01AtanP6 : Rat := ((4674348129625446002194320858200458927778025278020928731785106655913340643040545885913809311615502778414662591735784140869140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G035082P01AtanH6_exact : hsum (-q11EdgeS001G035082P01AtanDown ^ 2) 6 0 = q11EdgeS001G035082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge8 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (-1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082P01AtanH5_exact : hsum (-q11EdgeS001G035082P01AtanDown ^ 2) 5 1 = q11EdgeS001G035082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge8 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (-1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1293064461270006415225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH6)) = q11EdgeS001G035082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P01AtanDown ^ 2) 5 0 q11EdgeS001G035082P01AtanH6 q11EdgeS001G035082P01AtanH5 q11EdgeS001G035082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_81378d3364e195f8 : q11EdgeS001G035082P01AtanH4 = N3.frac (3312908423788800172704959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanH4_exact : hsum (-q11EdgeS001G035082P01AtanDown ^ 2) 4 2 = q11EdgeS001G035082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge8 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (-1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P01AtanH4 = N3.frac (3312908423788800172704959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_81378d3364e195f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1293064461270006415225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1293064461270006415225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH5) = N3.frac (-1293064461270006415225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1293064461270006415225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312908423788800172704959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH5)) = N3.frac (3312908423788800172704959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312908423788800172704959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312908423788800172704959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH5)) = q11EdgeS001G035082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P01AtanDown ^ 2) 4 1 q11EdgeS001G035082P01AtanH5 q11EdgeS001G035082P01AtanH4 q11EdgeS001G035082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_765b899fbcb57c5b : q11EdgeS001G035082P01AtanH3 = N3.frac (9013054751961258489380880356052515003022888404239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanH3_exact : hsum (-q11EdgeS001G035082P01AtanDown ^ 2) 3 3 = q11EdgeS001G035082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge8 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (-1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P01AtanH3 = N3.frac (9013054751961258489380880356052515003022888404239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_765b899fbcb57c5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P01AtanH4 = N3.frac (3312908423788800172704959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_81378d3364e195f8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1293064461270006415225 : Int) * (3312908423788800172704959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4283804146243331000631363768498025871170600775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH4) = N3.frac (-4283804146243331000631363768498025871170600775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4283804146243331000631363768498025871170600775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9013054751961258489380880356052515003022888404239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH4)) = N3.frac (9013054751961258489380880356052515003022888404239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9013054751961258489380880356052515003022888404239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9013054751961258489380880356052515003022888404239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH4)) = q11EdgeS001G035082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P01AtanDown ^ 2) 3 2 q11EdgeS001G035082P01AtanH4 q11EdgeS001G035082P01AtanH3 q11EdgeS001G035082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c7c8cf4f1779159 : q11EdgeS001G035082P01AtanH2 = N3.frac (19073368569367233538742859884111405236021121241991800566976353182950954637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanH2_exact : hsum (-q11EdgeS001G035082P01AtanDown ^ 2) 2 4 = q11EdgeS001G035082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge8 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (-1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P01AtanH2 = N3.frac (19073368569367233538742859884111405236021121241991800566976353182950954637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0c7c8cf4f1779159
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P01AtanH3 = N3.frac (9013054751961258489380880356052515003022888404239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_765b899fbcb57c5b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1293064461270006415225 : Int) * (9013054751961258489380880356052515003022888404239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-11654460787241856005256673224101863634670565772902192786832793084138775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH3) = N3.frac (-11654460787241856005256673224101863634670565772902192786832793084138775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-11654460787241856005256673224101863634670565772902192786832793084138775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19073368569367233538742859884111405236021121241991800566976353182950954637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH3)) = N3.frac (19073368569367233538742859884111405236021121241991800566976353182950954637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19073368569367233538742859884111405236021121241991800566976353182950954637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19073368569367233538742859884111405236021121241991800566976353182950954637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH3)) = q11EdgeS001G035082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P01AtanDown ^ 2) 2 3 q11EdgeS001G035082P01AtanH3 q11EdgeS001G035082P01AtanH2 q11EdgeS001G035082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e18329dd60b02a16 : q11EdgeS001G035082P01AtanH1 = N3.frac (1922461932933508084197029729234828113425865837168119470650802410140692977047394879008676603404511) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanH1_exact : hsum (-q11EdgeS001G035082P01AtanDown ^ 2) 1 5 = q11EdgeS001G035082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge8 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (-1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P01AtanH1 = N3.frac (1922461932933508084197029729234828113425865837168119470650802410140692977047394879008676603404511) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e18329dd60b02a16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P01AtanH2 = N3.frac (19073368569367233538742859884111405236021121241991800566976353182950954637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0c7c8cf4f1779159
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1293064461270006415225 : Int) * (19073368569367233538742859884111405236021121241991800566976353182950954637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-4932619010750622964103138441603677485168321677141427231098415667638103637479992301105592229665 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH2) = N3.frac (-4932619010750622964103138441603677485168321677141427231098415667638103637479992301105592229665) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-4932619010750622964103138441603677485168321677141427231098415667638103637479992301105592229665 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1922461932933508084197029729234828113425865837168119470650802410140692977047394879008676603404511 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH2)) = N3.frac (1922461932933508084197029729234828113425865837168119470650802410140692977047394879008676603404511) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1922461932933508084197029729234828113425865837168119470650802410140692977047394879008676603404511 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1922461932933508084197029729234828113425865837168119470650802410140692977047394879008676603404511 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH2)) = q11EdgeS001G035082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P01AtanDown ^ 2) 1 4 q11EdgeS001G035082P01AtanH2 q11EdgeS001G035082P01AtanH1 q11EdgeS001G035082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b33e8d5e1d1526e5 : q11EdgeS001G035082P01AtanH0 = N3.frac (1745071911618867180188350710770837953056198483730362214718656466423495228154380131308136122013945058348515412580383823257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanH0_exact : hsum (-q11EdgeS001G035082P01AtanDown ^ 2) 0 6 = q11EdgeS001G035082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge8 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (-1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P01AtanH0 = N3.frac (1745071911618867180188350710770837953056198483730362214718656466423495228154380131308136122013945058348515412580383823257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b33e8d5e1d1526e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P01AtanH1 = N3.frac (1922461932933508084197029729234828113425865837168119470650802410140692977047394879008676603404511) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e18329dd60b02a16
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1293064461270006415225 : Int) * (1922461932933508084197029729234828113425865837168119470650802410140692977047394879008676603404511 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2485867203620761834649275750731606426698112393321275898186242641611023855064153729309414922710720152540152045704079975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH1) = N3.frac (-2485867203620761834649275750731606426698112393321275898186242641611023855064153729309414922710720152540152045704079975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2485867203620761834649275750731606426698112393321275898186242641611023855064153729309414922710720152540152045704079975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1745071911618867180188350710770837953056198483730362214718656466423495228154380131308136122013945058348515412580383823257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH1)) = N3.frac (1745071911618867180188350710770837953056198483730362214718656466423495228154380131308136122013945058348515412580383823257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1745071911618867180188350710770837953056198483730362214718656466423495228154380131308136122013945058348515412580383823257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1745071911618867180188350710770837953056198483730362214718656466423495228154380131308136122013945058348515412580383823257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P01AtanDown ^ 2)) * q11EdgeS001G035082P01AtanH1)) = q11EdgeS001G035082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P01AtanDown ^ 2) 0 5 q11EdgeS001G035082P01AtanH1 q11EdgeS001G035082P01AtanH0 q11EdgeS001G035082P01AtanH1_exact hBridge33
theorem q11EdgeS001G035082P01AtanP0_exact : (q11EdgeS001G035082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G035082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9352ecd01d8cf343 : q11EdgeS001G035082P01AtanP1 = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanP1_exact : (q11EdgeS001G035082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G035082P01AtanP1 = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9352ecd01d8cf343
  have hBridge2 : q11EdgeS001G035082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge10 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1293064461270006415225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P01AtanP0 * (q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1293064461270006415225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1293064461270006415225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P01AtanP0 * (q11EdgeS001G035082P01AtanDown ^ 2)) = q11EdgeS001G035082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P01AtanDown ^ 2) 0 q11EdgeS001G035082P01AtanP0 q11EdgeS001G035082P01AtanP1 q11EdgeS001G035082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6484aabd735c4985 : q11EdgeS001G035082P01AtanP2 = N3.frac (1672015700999491920611817101712655111800625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanP2_exact : (q11EdgeS001G035082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G035082P01AtanP2 = N3.frac (1672015700999491920611817101712655111800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6484aabd735c4985
  have hBridge2 : q11EdgeS001G035082P01AtanP1 = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9352ecd01d8cf343
  have hBridge3 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge10 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1293064461270006415225 : Int) * (1293064461270006415225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1672015700999491920611817101712655111800625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P01AtanP1 * (q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (1672015700999491920611817101712655111800625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1672015700999491920611817101712655111800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1672015700999491920611817101712655111800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P01AtanP1 * (q11EdgeS001G035082P01AtanDown ^ 2)) = q11EdgeS001G035082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P01AtanDown ^ 2) 1 q11EdgeS001G035082P01AtanP1 q11EdgeS001G035082P01AtanP2 q11EdgeS001G035082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_801733840e2e4723 : q11EdgeS001G035082P01AtanP3 = N3.frac (2162024081647900147226562333887403583426153119842183351164515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanP3_exact : (q11EdgeS001G035082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G035082P01AtanP3 = N3.frac (2162024081647900147226562333887403583426153119842183351164515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_801733840e2e4723
  have hBridge2 : q11EdgeS001G035082P01AtanP2 = N3.frac (1672015700999491920611817101712655111800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6484aabd735c4985
  have hBridge3 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge10 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1672015700999491920611817101712655111800625 : Int) * (1293064461270006415225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2162024081647900147226562333887403583426153119842183351164515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P01AtanP2 * (q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (2162024081647900147226562333887403583426153119842183351164515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2162024081647900147226562333887403583426153119842183351164515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2162024081647900147226562333887403583426153119842183351164515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P01AtanP2 * (q11EdgeS001G035082P01AtanDown ^ 2)) = q11EdgeS001G035082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P01AtanDown ^ 2) 2 q11EdgeS001G035082P01AtanP2 q11EdgeS001G035082P01AtanP3 q11EdgeS001G035082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a920ef78ccf70689 : q11EdgeS001G035082P01AtanP4 = N3.frac (2795636504388822367571207698552411370965354597555916047437255863351811318129750390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanP4_exact : (q11EdgeS001G035082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G035082P01AtanP4 = N3.frac (2795636504388822367571207698552411370965354597555916047437255863351811318129750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a920ef78ccf70689
  have hBridge2 : q11EdgeS001G035082P01AtanP3 = N3.frac (2162024081647900147226562333887403583426153119842183351164515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_801733840e2e4723
  have hBridge3 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge10 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2162024081647900147226562333887403583426153119842183351164515625 : Int) * (1293064461270006415225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2795636504388822367571207698552411370965354597555916047437255863351811318129750390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P01AtanP3 * (q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (2795636504388822367571207698552411370965354597555916047437255863351811318129750390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2795636504388822367571207698552411370965354597555916047437255863351811318129750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2795636504388822367571207698552411370965354597555916047437255863351811318129750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P01AtanP3 * (q11EdgeS001G035082P01AtanDown ^ 2)) = q11EdgeS001G035082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P01AtanDown ^ 2) 3 q11EdgeS001G035082P01AtanP3 q11EdgeS001G035082P01AtanP4 q11EdgeS001G035082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1f8c0ee6c8bd35b8 : q11EdgeS001G035082P01AtanP5 = N3.frac (3614938210454296519970383468874923370257646308416395543797751122723684059225880243936851032521699697265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanP5_exact : (q11EdgeS001G035082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G035082P01AtanP5 = N3.frac (3614938210454296519970383468874923370257646308416395543797751122723684059225880243936851032521699697265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1f8c0ee6c8bd35b8
  have hBridge2 : q11EdgeS001G035082P01AtanP4 = N3.frac (2795636504388822367571207698552411370965354597555916047437255863351811318129750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a920ef78ccf70689
  have hBridge3 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge10 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2795636504388822367571207698552411370965354597555916047437255863351811318129750390625 : Int) * (1293064461270006415225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3614938210454296519970383468874923370257646308416395543797751122723684059225880243936851032521699697265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P01AtanP4 * (q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (3614938210454296519970383468874923370257646308416395543797751122723684059225880243936851032521699697265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3614938210454296519970383468874923370257646308416395543797751122723684059225880243936851032521699697265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3614938210454296519970383468874923370257646308416395543797751122723684059225880243936851032521699697265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P01AtanP4 * (q11EdgeS001G035082P01AtanDown ^ 2)) = q11EdgeS001G035082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P01AtanDown ^ 2) 4 q11EdgeS001G035082P01AtanP4 q11EdgeS001G035082P01AtanP5 q11EdgeS001G035082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d646a518e9555f7 : q11EdgeS001G035082P01AtanP6 = N3.frac (4674348129625446002194320858200458927778025278020928731785106655913340643040545885913809311615502778414662591735784140869140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanP6_exact : (q11EdgeS001G035082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G035082P01AtanP6 = N3.frac (4674348129625446002194320858200458927778025278020928731785106655913340643040545885913809311615502778414662591735784140869140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d646a518e9555f7
  have hBridge2 : q11EdgeS001G035082P01AtanP5 = N3.frac (3614938210454296519970383468874923370257646308416395543797751122723684059225880243936851032521699697265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1f8c0ee6c8bd35b8
  have hBridge3 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35959205515 : Int) * (35959205515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1293064461270006415225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P01AtanDown ^ 2) = (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanDown) := pow_two q11EdgeS001G035082P01AtanDown
  have hBridge10 : (q11EdgeS001G035082P01AtanDown ^ 2) = N3.frac (1293064461270006415225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3614938210454296519970383468874923370257646308416395543797751122723684059225880243936851032521699697265625 : Int) * (1293064461270006415225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4674348129625446002194320858200458927778025278020928731785106655913340643040545885913809311615502778414662591735784140869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P01AtanP5 * (q11EdgeS001G035082P01AtanDown ^ 2)) = N3.frac (4674348129625446002194320858200458927778025278020928731785106655913340643040545885913809311615502778414662591735784140869140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4674348129625446002194320858200458927778025278020928731785106655913340643040545885913809311615502778414662591735784140869140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4674348129625446002194320858200458927778025278020928731785106655913340643040545885913809311615502778414662591735784140869140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P01AtanP5 * (q11EdgeS001G035082P01AtanDown ^ 2)) = q11EdgeS001G035082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P01AtanDown ^ 2) 5 q11EdgeS001G035082P01AtanP5 q11EdgeS001G035082P01AtanP6 q11EdgeS001G035082P01AtanP5_exact hBridge19
def q11EdgeS001G035082P01AtanSeries : QI := ⟨((246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185 : Rat) / (9009 * 2 ^ 507)), ((246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G035082P01AtanShifted : QI := ⟨((246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185 : Rat) / (9009 * 2 ^ 507)), ((246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G035082P01AtanPositive : QI := ⟨((541950290151976298901024276893064890027040404183048357280554672891075220961578268345126480075907295976653192566824349813811553445537698884474262947698811570523466057913721 : Rat) / (859165191650390625 * 2 ^ 507)), ((541950290152303725623645815094469759018465620471134536335172665723253690474182798791935211930946490816008620638785539362018457455794390632312372946162557571371393102899847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G035082P01AtanValue : QI := ⟨((1655292717699 : Rat) / 1099511627776), ((1655292717701 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9bda7c58797917e0 : q11EdgeS001G035082P01AtanSeries.lo = N3.frac (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40c87e8a14c427b6 : q11EdgeS001G035082P01AtanSeries.hi = N3.frac (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanSeries_exact : atser q11EdgeS001G035082P01AtanRatio = q11EdgeS001G035082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082P01AtanRatio q11EdgeS001G035082P01AtanDown q11EdgeS001G035082P01AtanUp q11EdgeS001G035082P01AtanH0 q11EdgeS001G035082P01AtanP6 q11EdgeS001G035082P01AtanSeries
    q11EdgeS001G035082P01AtanDown_exact q11EdgeS001G035082P01AtanUp_exact q11EdgeS001G035082P01AtanH0_exact q11EdgeS001G035082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P01AtanDown = N3.frac (35959205515) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G035082P01AtanUp = N3.frac (71918411031) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082P01AtanH0 = N3.frac (1745071911618867180188350710770837953056198483730362214718656466423495228154380131308136122013945058348515412580383823257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b33e8d5e1d1526e5
  have hBridge7 : q11EdgeS001G035082P01AtanP6 = N3.frac (4674348129625446002194320858200458927778025278020928731785106655913340643040545885913809311615502778414662591735784140869140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d646a518e9555f7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (35959205515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35959205515 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (35959205515 : Int) * (1745071911618867180188350710770837953056198483730362214718656466423495228154380131308136122013945058348515412580383823257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (62751399508356761283881439617504886022709763621091478724458725780806161933825169289141952603094566049072932216123038358079899662355 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanH0) = N3.frac (62751399508356761283881439617504886022709763621091478724458725780806161933825169289141952603094566049072932216123038358079899662355) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35959205515 : Int) * (4674348129625446002194320858200458927778025278020928731785106655913340643040545885913809311615502778414662591735784140869140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (168085845041857272766440724705881475651286553273219588737428963056182206213297243989362412612902541069066358025609602501191138455810546875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanP6) = N3.frac (168085845041857272766440724705881475651286553273219588737428963056182206213297243989362412612902541069066358025609602501191138455810546875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (168085845041857272766440724705881475651286553273219588737428963056182206213297243989362412612902541069066358025609602501191138455810546875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (168085845041857272766440724705881475651286553273219588737428963056182206213297243989362412612902541069066358025609602501191138455810546875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanP6) / (13 : Rat)) = N3.frac (168085845041857272766440724705881475651286553273219588737428963056182206213297243989362412612902541069066358025609602501191138455810546875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((62751399508356761283881439617504886022709763621091478724458725780806161933825169289141952603094566049072932216123038358079899662355 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (168085845041857272766440724705881475651286553273219588737428963056182206213297243989362412612902541069066358025609602501191138455810546875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanH0) - ((q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanP6) / (13 : Rat))) = N3.frac (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((62751399508356761283881439617504886022709763621091478724458725780806161933825169289141952603094566049072932216123038358079899662355 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (168085845041857272766440724705881475651286553273219588737428963056182206213297243989362412612902541069066358025609602501191138455810546875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (246550808018467133063534439294118097883760426833275473868419607019668625361870576714332330782068072059586358356549461827446538608805214313482782125091898935 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanH0) + ((q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanP6) / (13 : Rat))) = N3.frac (246550808018467133063534439294118097883760426833275473868419607019668625361870576714332330782068072059586358356549461827446538608805214313482782125091898935) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((71918411031 : Int) * 549755813888 - (35959205515 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G035082P01AtanUp - q11EdgeS001G035082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((246550808018467133063534439294118097883760426833275473868419607019668625361870576714332330782068072059586358356549461827446538608805214313482782125091898935 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanH0) + ((q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P01AtanUp - q11EdgeS001G035082P01AtanDown)) = N3.frac (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082P01AtanSeries.lo = N3.frac (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bda7c58797917e0
  have hBridge52 : q11EdgeS001G035082P01AtanSeries.hi = N3.frac (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40c87e8a14c427b6
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanH0) - ((q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanP6) / (13 : Rat))) = q11EdgeS001G035082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanH0) + ((q11EdgeS001G035082P01AtanDown * q11EdgeS001G035082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P01AtanUp - q11EdgeS001G035082P01AtanDown)) = q11EdgeS001G035082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dbf73860b4d4697d : q11EdgeS001G035082P01AtanShifted.lo = N3.frac (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da1f0e6e27d69292 : q11EdgeS001G035082P01AtanShifted.hi = N3.frac (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanShifted_exact : atanS q11EdgeS001G035082P01AtanReduced = q11EdgeS001G035082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082P01AtanReduced q11EdgeS001G035082P01AtanRatio q11EdgeS001G035082P01AtanIndex q11EdgeS001G035082P01AtanSeries q11EdgeS001G035082P01AtanShifted
    q11EdgeS001G035082P01AtanIndex_exact q11EdgeS001G035082P01AtanRatio_exact q11EdgeS001G035082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P01AtanSeries.lo = N3.frac (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bda7c58797917e0
  have hBridge5 : q11EdgeS001G035082P01AtanSeries.hi = N3.frac (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40c87e8a14c427b6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082P01AtanSeries.lo) = N3.frac (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082P01AtanSeries.hi) = N3.frac (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082P01AtanShifted.lo = N3.frac (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dbf73860b4d4697d
  have hBridge17 : q11EdgeS001G035082P01AtanShifted.hi = N3.frac (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da1f0e6e27d69292
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082P01AtanSeries.lo) = q11EdgeS001G035082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082P01AtanSeries.hi) = q11EdgeS001G035082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a7723cad872e443f : q11EdgeS001G035082P01AtanPositive.lo = N3.frac (541950290151976298901024276893064890027040404183048357280554672891075220961578268345126480075907295976653192566824349813811553445537698884474262947698811570523466057913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fbc681d56f57852 : q11EdgeS001G035082P01AtanPositive.hi = N3.frac (541950290152303725623645815094469759018465620471134536335172665723253690474182798791935211930946490816008620638785539362018457455794390632312372946162557571371393102899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P01AtanPositive_exact : atanP q11EdgeS001G035082P01AtanMagnitude = q11EdgeS001G035082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082P01AtanMagnitude q11EdgeS001G035082P01AtanReduced q11EdgeS001G035082P01AtanShifted q11EdgeS001G035082P01AtanPositive
    q11EdgeS001G035082P01AtanReduced_exact q11EdgeS001G035082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P01AtanMagnitude = N3.frac (5074087241928048484727) (331893072025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (331893072025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331893072024999999999 rfl
  have hInt7 : (1 : Int) * 331893072025000000000 < (5074087241928048484727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4742194169903048484726 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082P01AtanShifted.lo = N3.frac (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dbf73860b4d4697d
  have hBridge24 : q11EdgeS001G035082P01AtanShifted.hi = N3.frac (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da1f0e6e27d69292
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (246550808021900218108675647059317903723995611800132055981123308813869082521204679985209682890425474120438286965946297865346044500610034969353718180063135287 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (541950290151976298901024276893064890027040404183048357280554672891075220961578268345126480075907295976653192566824349813811553445537698884474262947698811570523466057913721 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P01AtanShifted.hi) = N3.frac (541950290151976298901024276893064890027040404183048357280554672891075220961578268345126480075907295976653192566824349813811553445537698884474262947698811570523466057913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (246550808018466900096553211279938043596915984481550221185256770337318635285327780845794519152087902803282476873627540101474315113896147662564882371673930185 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (541950290152303725623645815094469759018465620471134536335172665723253690474182798791935211930946490816008620638785539362018457455794390632312372946162557571371393102899847 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P01AtanShifted.lo) = N3.frac (541950290152303725623645815094469759018465620471134536335172665723253690474182798791935211930946490816008620638785539362018457455794390632312372946162557571371393102899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082P01AtanPositive.lo = N3.frac (541950290151976298901024276893064890027040404183048357280554672891075220961578268345126480075907295976653192566824349813811553445537698884474262947698811570523466057913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7723cad872e443f
  have hBridge46 : q11EdgeS001G035082P01AtanPositive.hi = N3.frac (541950290152303725623645815094469759018465620471134536335172665723253690474182798791935211930946490816008620638785539362018457455794390632312372946162557571371393102899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fbc681d56f57852
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (541950290151976298901024276893064890027040404183048357280554672891075220961578268345126480075907295976653192566824349813811553445537698884474262947698811570523466057913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (541950290151976298901024276893064890027040404183048357280554672891075220961578268345126480075907295976653192566824349813811553445537698884474262947698811570523466057913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P01AtanShifted.hi) = q11EdgeS001G035082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (541950290152303725623645815094469759018465620471134536335172665723253690474182798791935211930946490816008620638785539362018457455794390632312372946162557571371393102899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (541950290152303725623645815094469759018465620471134536335172665723253690474182798791935211930946490816008620638785539362018457455794390632312372946162557571371393102899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P01AtanShifted.lo) = q11EdgeS001G035082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082P01AtanValue_exact : atanI q11EdgeS001G035082P01AtanArgument = q11EdgeS001G035082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082P01AtanArgument q11EdgeS001G035082P01AtanMagnitude q11EdgeS001G035082P01AtanPositive q11EdgeS001G035082P01AtanValue
    q11EdgeS001G035082P01AtanMagnitude_exact q11EdgeS001G035082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P01AtanArgument = N3.frac (5074087241928048484727) (331893072025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (331893072025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331893072024999999999 rfl
  have hInt7 : (0 : Int) * 331893072025000000000 ≤ (5074087241928048484727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5074087241928048484727 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P01AtanPositive.lo = N3.frac (541950290151976298901024276893064890027040404183048357280554672891075220961578268345126480075907295976653192566824349813811553445537698884474262947698811570523466057913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7723cad872e443f
  have hBridge10 : q11EdgeS001G035082P01AtanPositive.hi = N3.frac (541950290152303725623645815094469759018465620471134536335172665723253690474182798791935211930946490816008620638785539362018457455794390632312372946162557571371393102899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fbc681d56f57852
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1655292717699 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (541950290151976298901024276893064890027040404183048357280554672891075220961578268345126480075907295976653192566824349813811553445537698884474262947698811570523466057913721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42268003308974809462087471853274877162106354759037223116644345853416469243819627373752985702359487524647543379947592738458748529553395712754593639394385742201263275114496 rfl
  have hInt13 : (541950290151976298901024276893064890027040404183048357280554672891075220961578268345126480075907295976653192566824349813811553445537698884474262947698811570523466057913721 : Int) * 1099511627776 < ((1655292717699 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 317717055120423897898127689019770054018554389782002458138909510777175197892529409063544136633627701828042131147703636262054413875498868764997319264080814257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G035082P01AtanPositive.lo) = N3.frac (1655292717699) 1099511627776 := root129_rdn_cert (1655292717699 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1655292717701 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (541950290152303725623645815094469759018465620471134536335172665723253690474182798791935211930946490816008620638785539362018457455794390632312372946162557571371393102899847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42292433646544411925507145754196893067948898329223650627539895167021423030291937400905049466477844195290653698547414096662929386647984573216905450833727210190240871350271 rfl
  have hInt17 : (541950290152303725623645815094469759018465620471134536335172665723253690474182798791935211930946490816008620638785539362018457455794390632312372946162557571371393102899847 : Int) * 1099511627776 ≤ (1655292717701 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 317692624782854295434708015118848038112711846211816030628013961463570244106057099036392072869509345157399020829103814903850233018404279904535007452641472789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G035082P01AtanPositive.hi) = N3.frac (1655292717701) 1099511627776 := root129_rup_cert (1655292717701 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082P01AtanValue.lo = N3.frac (1655292717699) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G035082P01AtanValue.hi = N3.frac (1655292717701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655292717699 : Int) * 1099511627776 = (1655292717699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082P01AtanPositive.lo) = q11EdgeS001G035082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655292717701 : Int) * 1099511627776 = (1655292717701 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082P01AtanPositive.hi) = q11EdgeS001G035082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082P01 : EV := ⟨⟨((-216732868879 : Rat) / 549755813888), ((-216732868877 : Rat) / 549755813888)⟩, ⟨((1553907610707 : Rat) / 2199023255552), ((1553907610709 : Rat) / 2199023255552)⟩, ⟨((1655292717699 : Rat) / 1099511627776), ((1655292717701 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G035082P01AtU_exact : edge q11EdgeS001G035082P01U q11EdgeS001G035082Y = q11EdgeS001G035082P01 := by
  refine q11Edge082_exact q11EdgeS001G035082P01U q11EdgeS001G035082Y q11EdgeS001G035082P01LogArgument q11EdgeS001G035082P01AtanArgument q11EdgeS001G035082P01LogValue q11EdgeS001G035082P01AtanValue q11EdgeS001G035082P01
    q11EdgeS001G035082P01LogArgument_exact q11EdgeS001G035082P01AtanArgument_exact q11EdgeS001G035082P01LogValue_exact q11EdgeS001G035082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P01U = N3.frac (5074087241928048484727) (2508402052688407302500) := rfl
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
  have hInt18 : (0 : Int) * 2508402052688407302500 ≤ (5074087241928048484727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5074087241928048484727 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082P01LogValue.lo = N3.frac (1553907610707) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G035082P01LogValue.hi = N3.frac (1553907610709) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1553907610707 : Int) * (2199023255552 : Int) = (1553907610707 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.lo) = N3.frac (1553907610707) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1553907610709 : Int) * (2199023255552 : Int) = (1553907610709 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.hi) = N3.frac (1553907610709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082P01AtanValue.lo = N3.frac (1655292717699) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G035082P01AtanValue.hi = N3.frac (1655292717701) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1553907610707 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-645115644845 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.lo) - (1 : Rat)) = N3.frac (-645115644845) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1103206889627236172038664093696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5074087241928048484727 : Int) * (-645115644845 : Int) * (1103206889627236172038664093696000 : Int) = (-654674612615240103863416747756463 : Int) * 2508402052688407302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.lo) - (1 : Rat))) = N3.frac (-654674612615240103863416747756463) (1103206889627236172038664093696000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (1655292717699 : Int) * (8618803825212782594052063232 : Int) = (1716813078680413122720234375 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082P01AtanValue.lo) = N3.frac (1716813078680413122720234375) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1103206889627236172038664093696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1103206889627236172038664093696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-654674612615240103863416747756463 : Int) * 8618803825212782594052063232 + (1716813078680413122720234375 : Int) * 1103206889627236172038664093696000) * (1103206889627236172038664093696000 : Int) = (-434922538544147224155226747756463 : Int) * 1103206889627236172038664093696000 * 8618803825212782594052063232 := rfl
  have hBridge57 : ((q11EdgeS001G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P01AtanValue.lo)) = N3.frac (-434922538544147224155226747756463) (1103206889627236172038664093696000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1553907610709 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-645115644843 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.hi) - (1 : Rat)) = N3.frac (-645115644843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2508402052688407302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5516034448136180860193320468480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5074087241928048484727 : Int) * (-645115644843 : Int) * (5516034448136180860193320468480000 : Int) = (-3273373063066052344833227641812861 : Int) * 2508402052688407302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3273373063066052344833227641812861) (5516034448136180860193320468480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (1655292717701 : Int) * (8618803825212782594052063232 : Int) = (1716813078682487454420390625 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082P01AtanValue.hi) = N3.frac (1716813078682487454420390625) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5516034448136180860193320468480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5516034448136180860193320468480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3273373063066052344833227641812861 : Int) * 8618803825212782594052063232 + (1716813078682487454420390625 : Int) * 5516034448136180860193320468480000) * (5516034448136180860193320468480000 : Int) = (-2174612692709260374004177641812861 : Int) * 5516034448136180860193320468480000 * 8618803825212782594052063232 := rfl
  have hBridge77 : ((q11EdgeS001G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P01AtanValue.hi)) = N3.frac (-2174612692709260374004177641812861) (5516034448136180860193320468480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1103206889627236172038664093696000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-433465737758 : Int) * 1103206889627236172038664093696000 ≤ (-434922538544147224155226747756463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 832989254538034350597887819251712 rfl
  have hInt80 : (-434922538544147224155226747756463 : Int) * 1099511627776 < ((-433465737758 : Int)+1) * 1103206889627236172038664093696000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270217635089201821440776274444287 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P01AtanValue.lo))) = N3.frac (-433465737758) 1099511627776 := root129_rdn_cert (-433465737758 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5516034448136180860193320468480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-433465737754 : Int)-1) * 5516034448136180860193320468480000 < (-2174612692709260374004177641812861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234559941460254818901545780772863 rfl
  have hInt84 : (-2174612692709260374004177641812861 : Int) * 1099511627776 ≤ (-433465737754 : Int) * 5516034448136180860193320468480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5281474506675926041291774687707136 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P01AtanValue.hi))) = N3.frac (-433465737754) 1099511627776 := root129_rup_cert (-433465737754 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082P01.g.lo = N3.frac (-216732868879) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-433465737758 : Int) * 549755813888 = (-216732868879 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P01AtanValue.lo))) = q11EdgeS001G035082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082P01.g.hi = N3.frac (-216732868877) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-433465737754 : Int) * 549755813888 = (-216732868877 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P01AtanValue.hi))) = q11EdgeS001G035082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082P01.l.lo = N3.frac (1553907610707) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1553907610707 : Int) * 2199023255552 = (1553907610707 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.lo) = q11EdgeS001G035082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082P01.l.hi = N3.frac (1553907610709) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1553907610709 : Int) * 2199023255552 = (1553907610709 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P01LogValue.hi) = q11EdgeS001G035082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082P01.a.lo = N3.frac (1655292717699) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1655292717699 : Int) * 1099511627776 = (1655292717699 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G035082P01AtanValue.lo = q11EdgeS001G035082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082P01.a.hi = N3.frac (1655292717701) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1655292717701 : Int) * 1099511627776 = (1655292717701 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G035082P01AtanValue.hi = q11EdgeS001G035082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082P01_exact : edge (q11EdgeS001G035082X - pinnedEdge 1) q11EdgeS001G035082Y = q11EdgeS001G035082P01 := by
  rw [q11EdgeS001G035082P01U_exact]
  exact q11EdgeS001G035082P01AtU_exact

end Li2Lean.P0.Q11Data
end
