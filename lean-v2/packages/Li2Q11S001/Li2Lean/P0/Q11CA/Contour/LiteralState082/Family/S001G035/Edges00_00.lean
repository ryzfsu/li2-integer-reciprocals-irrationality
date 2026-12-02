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
def q11EdgeS001G035082P00U : Rat := ((10775274997028198795079 : Rat) / 5016804105376814605000)
def q11EdgeS001G035082P00LogArgument : Rat := ((116547163306613816902523845851569907434616241 : Rat) / 25168323431725661139517896296541306025000000)
def q11EdgeS001G035082P00AtanArgument : Rat := ((10775274997028198795079 : Rat) / 663786144050000000000)
theorem q11EdgeS001G035082P00U_exact : q11EdgeS001G035082X - pinnedEdge 0 = q11EdgeS001G035082P00U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 32 - (8 : Int) * 5016804105376814605000) * (5016804105376814605000 : Int) = (10775274997028198795079 : Int) * 5016804105376814605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G035082X - pinnedEdge 0) = N3.frac (10775274997028198795079) (5016804105376814605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082P00U = N3.frac (10775274997028198795079) (5016804105376814605000) := rfl
  have hInt9 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10775274997028198795079 : Int) * 5016804105376814605000 = (10775274997028198795079 : Int) * 5016804105376814605000 := rfl
  have hBridge12 : (q11EdgeS001G035082X - pinnedEdge 0) = q11EdgeS001G035082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082P00LogArgument_exact : q11EdgeS001G035082P00U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082P00LogArgument := by
  have hBridge1 : q11EdgeS001G035082P00U = N3.frac (10775274997028198795079) (5016804105376814605000) := rfl
  have hInt2 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10775274997028198795079 : Int) * (10775274997028198795079 : Int) * (25168323431725661139517896296541306025000000 : Int) = (116106551261581049552121345851569907434616241 : Int) * 5016804105376814605000 * 5016804105376814605000 := rfl
  have hBridge6 : (q11EdgeS001G035082P00U * q11EdgeS001G035082P00U) = N3.frac (116106551261581049552121345851569907434616241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00U ^ 2) = (q11EdgeS001G035082P00U * q11EdgeS001G035082P00U) := pow_two q11EdgeS001G035082P00U
  have hBridge8 : (q11EdgeS001G035082P00U ^ 2) = N3.frac (116106551261581049552121345851569907434616241) (25168323431725661139517896296541306025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt10 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132757228810000000 : Int) * (132757228810000000 : Int) * (1006732937269026445580715851861652241 : Int) = (17624481801310694016100000000000000 : Int) * 1003360821075362921 * 1003360821075362921 := rfl
  have hBridge14 : (q11EdgeS001G035082Y * q11EdgeS001G035082Y) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G035082Y ^ 2) = (q11EdgeS001G035082Y * q11EdgeS001G035082Y) := pow_two q11EdgeS001G035082Y
  have hBridge16 : (q11EdgeS001G035082Y ^ 2) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := hBridge15.trans hBridge14
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116106551261581049552121345851569907434616241 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 25168323431725661139517896296541306025000000) * (25168323431725661139517896296541306025000000 : Int) = (116547163306613816902523845851569907434616241 : Int) * 25168323431725661139517896296541306025000000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082P00U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (116547163306613816902523845851569907434616241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082P00LogArgument = N3.frac (116547163306613816902523845851569907434616241) (25168323431725661139517896296541306025000000) := rfl
  have hInt23 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116547163306613816902523845851569907434616241 : Int) * 25168323431725661139517896296541306025000000 = (116547163306613816902523845851569907434616241 : Int) * 25168323431725661139517896296541306025000000 := rfl
  have hBridge26 : ((q11EdgeS001G035082P00U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082P00AtanArgument_exact : q11EdgeS001G035082P00U / q11EdgeS001G035082Y = q11EdgeS001G035082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G035082P00U = N3.frac (10775274997028198795079) (5016804105376814605000) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10775274997028198795079 : Int) * 1003360821075362921 * (663786144050000000000 : Int) = (10775274997028198795079 : Int) * 5016804105376814605000 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082P00U / q11EdgeS001G035082Y) = N3.frac (10775274997028198795079) (663786144050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082P00AtanArgument = N3.frac (10775274997028198795079) (663786144050000000000) := rfl
  have hInt10 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10775274997028198795079 : Int) * 663786144050000000000 = (10775274997028198795079 : Int) * 663786144050000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082P00U / q11EdgeS001G035082Y) = q11EdgeS001G035082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082P00LogK : Int := 2
def q11EdgeS001G035082P00LogDown : Rat := ((1272879395279 : Rat) / 1099511627776)
def q11EdgeS001G035082P00LogUp : Rat := ((79554962205 : Rat) / 68719476736)
def q11EdgeS001G035082P00LogY : Rat := ((173367767503 : Rat) / 2372391023055)
theorem q11EdgeS001G035082P00LogK_exact : logRed q11EdgeS001G035082P00LogArgument = q11EdgeS001G035082P00LogK := by
  have hBridge1 : q11EdgeS001G035082P00LogArgument = N3.frac (116547163306613816902523845851569907434616241) (25168323431725661139517896296541306025000000) := rfl
  have hInt2 : (25168323431725661139517896296541306025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2099998856997597504343748436813029864142639 : Int) * 116547163306613816902523845851569907434616241 + (9724482061514106630606860445862776165876778 : Int) * 25168323431725661139517896296541306025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082P00LogArgument.num = (116547163306613816902523845851569907434616241 : Int) ∧ q11EdgeS001G035082P00LogArgument.den = (25168323431725661139517896296541306025000000 : Nat) := N3.canonical hInt2 (-2099998856997597504343748436813029864142639) (9724482061514106630606860445862776165876778) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116547163306613816902523845851569907434616241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116547163306613816902523845851569907434616241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116547163306613816902523845851569907434616241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25168323431725661139517896296541306025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25168323431725661139517896296541306025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25168323431725661139517896296541306025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100673293726902644558071585186165224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116547163306613816902523845851569907434616241 : Int) * 1 * (100673293726902644558071585186165224100000000 : Int) = (116547163306613816902523845851569907434616241 : Int) * 25168323431725661139517896296541306025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082P00LogArgument / pow2z (2 : Int)) = N3.frac (116547163306613816902523845851569907434616241) (100673293726902644558071585186165224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100673293726902644558071585186165224100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100673293726902644558071585186165224099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116547163306613816902523845851569907434616241 : Int) * 3 ≤ (4 : Int) * 100673293726902644558071585186165224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53051684987769127524714803189951174096151277 rfl
  have hBridge42 : (q11EdgeS001G035082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100673293726902644558071585186165224100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100673293726902644558071585186165224099999999 rfl
  have hInt45 : (2 : Int) * 100673293726902644558071585186165224100000000 ≤ (116547163306613816902523845851569907434616241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148294902466036161591428367182379274103848723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G035082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G035082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116547163306613816902523845851569907434616241 : Int) - (Nat.log2 25168323431725661139517896296541306025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G035082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G035082P00LogDown_exact : rdn (q11EdgeS001G035082P00LogArgument / pow2z q11EdgeS001G035082P00LogK) = q11EdgeS001G035082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G035082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P00LogArgument = N3.frac (116547163306613816902523845851569907434616241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100673293726902644558071585186165224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116547163306613816902523845851569907434616241 : Int) * 1 * (100673293726902644558071585186165224100000000 : Int) = (116547163306613816902523845851569907434616241 : Int) * 25168323431725661139517896296541306025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P00LogArgument / pow2z q11EdgeS001G035082P00LogK) = N3.frac (116547163306613816902523845851569907434616241) (100673293726902644558071585186165224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100673293726902644558071585186165224100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1272879395279 : Int) * 100673293726902644558071585186165224100000000 ≤ (116547163306613816902523845851569907434616241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85274030322376524756408719105030407896310016 rfl
  have hInt18 : (116547163306613816902523845851569907434616241 : Int) * 1099511627776 < ((1272879395279 : Int)+1) * 100673293726902644558071585186165224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15399263404526119801662866081134816203689983 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082P00LogArgument / pow2z q11EdgeS001G035082P00LogK)) = N3.frac (1272879395279) 1099511627776 := root129_rdn_cert (1272879395279 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P00LogDown = N3.frac (1272879395279) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272879395279 : Int) * 1099511627776 = (1272879395279 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082P00LogArgument / pow2z q11EdgeS001G035082P00LogK)) = q11EdgeS001G035082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P00LogUp_exact : rup (q11EdgeS001G035082P00LogArgument / pow2z q11EdgeS001G035082P00LogK) = q11EdgeS001G035082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G035082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P00LogArgument = N3.frac (116547163306613816902523845851569907434616241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100673293726902644558071585186165224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116547163306613816902523845851569907434616241 : Int) * 1 * (100673293726902644558071585186165224100000000 : Int) = (116547163306613816902523845851569907434616241 : Int) * 25168323431725661139517896296541306025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P00LogArgument / pow2z q11EdgeS001G035082P00LogK) = N3.frac (116547163306613816902523845851569907434616241) (100673293726902644558071585186165224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100673293726902644558071585186165224100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1272879395280 : Int)-1) * 100673293726902644558071585186165224100000000 < (116547163306613816902523845851569907434616241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85274030322376524756408719105030407896310015 rfl
  have hInt18 : (116547163306613816902523845851569907434616241 : Int) * 1099511627776 ≤ (1272879395280 : Int) * 100673293726902644558071585186165224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15399263404526119801662866081134816203689984 rfl
  have hBridge19 : (rup (q11EdgeS001G035082P00LogArgument / pow2z q11EdgeS001G035082P00LogK)) = N3.frac (1272879395280) 1099511627776 := root129_rup_cert (1272879395280 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P00LogUp = N3.frac (79554962205) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272879395280 : Int) * 68719476736 = (79554962205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082P00LogArgument / pow2z q11EdgeS001G035082P00LogK)) = q11EdgeS001G035082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P00LogY_exact : logCoordinate q11EdgeS001G035082P00LogDown = q11EdgeS001G035082P00LogY := by
  have hBridge1 : q11EdgeS001G035082P00LogDown = N3.frac (1272879395279) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1272879395279 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (173367767503 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082P00LogDown - (1 : Rat)) = N3.frac (173367767503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1272879395279 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2372391023055 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082P00LogDown + (1 : Rat)) = N3.frac (2372391023055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173367767503 : Int) * 1099511627776 * (2372391023055 : Int) = (173367767503 : Int) * 1099511627776 * (2372391023055 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082P00LogDown - (1 : Rat)) / (q11EdgeS001G035082P00LogDown + (1 : Rat))) = N3.frac (173367767503) (2372391023055) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082P00LogDown = ((q11EdgeS001G035082P00LogDown - (1 : Rat)) / (q11EdgeS001G035082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082P00LogDown = N3.frac (173367767503) (2372391023055) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt23 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173367767503 : Int) * 2372391023055 = (173367767503 : Int) * 2372391023055 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082P00LogDown = q11EdgeS001G035082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082P00LogH0 : Rat := ((6914929805013455759873559808329752599395826416030783687102876952535721743960847589599546394231147798097472507342607803236836 : Rat) / 6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875)
def q11EdgeS001G035082P00LogH1 : Rat := ((410122634671805357310351273631657461209257827399330262327476554175761965796598695444884004907113329 : Rat) / 1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875)
def q11EdgeS001G035082P00LogH2 : Rat := ((43747994334742561648918135721032893349041163150512787422899069939531565856 : Rat) / 217905307217644141637897626612588387742494767690505831358502597991615921875)
def q11EdgeS001G035082P00LogH3 : Rat := ((38877939701620795141946941233768726473104115867263 : Rat) / 271014984520259207242867729184464759076552417233125)
def q11EdgeS001G035082P00LogH4 : Rat := ((767668373756447078056276 : Rat) / 6878958980999049439651475)
def q11EdgeS001G035082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P00LogP1 : Rat := ((30056382808974262855009 : Rat) / 5628239166271949541533025)
def q11EdgeS001G035082P00LogP2 : Rat := ((903386147559603599516480196681194287756390081 : Rat) / 31677076112757569677737786528054322489467165650625)
def q11EdgeS001G035082P00LogP3 : Rat := ((27152519875375956351099053657062345695794197916079490341398548765729 : Rat) / 178286160450799752249188967228481408152950264474050225656956671084049390625)
def q11EdgeS001G035082P00LogP4 : Rat := ((816106531602581888542204404355053744966109171464495998124030194246607325413460448635186561 : Rat) / 1003437151053436221228260263471797727271939907294097655493894496559862869883052752556373879562890625)
def q11EdgeS001G035082P00LogP5 : Rat := ((24529210326751453242662708756365960796092789178744920583737280766838201693020014618816039913958662144415208334049 : Rat) / 5647584274451292172386121775189508781761606404344551728826850257916249607326473242098349917851134622402097323255962900390625)
def q11EdgeS001G035082P00LogP6 : Rat := ((737259335582686340215840408212085266142279867013623997327728496776333635898813272220300152214455563998018345877272695765842109324901441 : Rat) / 31785955008288313718138944790993739099530624300444364550378931356202410669160964805708606613905259976228581887147032755624137986221518814433837890625)
theorem q11EdgeS001G035082P00LogH6_exact : hsum (q11EdgeS001G035082P00LogY ^ 2) 6 0 = q11EdgeS001G035082P00LogH6 := by
  have hBridge1 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt2 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge6 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge8 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082P00LogH5_exact : hsum (q11EdgeS001G035082P00LogY ^ 2) 5 1 = q11EdgeS001G035082P00LogH5 := by
  have hBridge1 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt2 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge6 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge8 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30056382808974262855009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5628239166271949541533025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH6)) = q11EdgeS001G035082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P00LogY ^ 2) 5 0 q11EdgeS001G035082P00LogH6 q11EdgeS001G035082P00LogH5 q11EdgeS001G035082P00LogH6_exact hBridge32
theorem q11EdgeS001G035082P00LogH4_exact : hsum (q11EdgeS001G035082P00LogY ^ 2) 4 2 = q11EdgeS001G035082P00LogH4 := by
  have hBridge1 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt2 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge6 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge8 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P00LogH4 = N3.frac (767668373756447078056276) (6878958980999049439651475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61910630828991444956863275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30056382808974262855009 : Int) * (1 : Int) * (61910630828991444956863275 : Int) = (30056382808974262855009 : Int) * 5628239166271949541533025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH5) = N3.frac (30056382808974262855009) (61910630828991444956863275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61910630828991444956863275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6878958980999049439651475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61910630828991444956863275 + (30056382808974262855009 : Int) * 9) * (6878958980999049439651475 : Int) = (767668373756447078056276 : Int) * 9 * 61910630828991444956863275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH5)) = N3.frac (767668373756447078056276) (6878958980999049439651475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6878958980999049439651475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6878958980999049439651475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (767668373756447078056276 : Int) * 6878958980999049439651475 = (767668373756447078056276 : Int) * 6878958980999049439651475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH5)) = q11EdgeS001G035082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P00LogY ^ 2) 4 1 q11EdgeS001G035082P00LogH5 q11EdgeS001G035082P00LogH4 q11EdgeS001G035082P00LogH5_exact hBridge32
theorem q11EdgeS001G035082P00LogH3_exact : hsum (q11EdgeS001G035082P00LogY ^ 2) 3 3 = q11EdgeS001G035082P00LogH3 := by
  have hBridge1 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt2 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge6 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge8 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P00LogH3 = N3.frac (38877939701620795141946941233768726473104115867263) (271014984520259207242867729184464759076552417233125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P00LogH4 = N3.frac (767668373756447078056276) (6878958980999049439651475) := rfl
  have hInt19 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6878958980999049439651475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38716426360037029606123961312066394153793202461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30056382808974262855009 : Int) * (767668373756447078056276 : Int) * (38716426360037029606123961312066394153793202461875 : Int) = (23073334511966505117568560243190331330130486484 : Int) * 5628239166271949541533025 * 6878958980999049439651475 := rfl
  have hBridge23 : ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH4) = N3.frac (23073334511966505117568560243190331330130486484) (38716426360037029606123961312066394153793202461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38716426360037029606123961312066394153793202461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (271014984520259207242867729184464759076552417233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38716426360037029606123961312066394153793202461875 + (23073334511966505117568560243190331330130486484 : Int) * 7) * (271014984520259207242867729184464759076552417233125 : Int) = (38877939701620795141946941233768726473104115867263 : Int) * 7 * 38716426360037029606123961312066394153793202461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH4)) = N3.frac (38877939701620795141946941233768726473104115867263) (271014984520259207242867729184464759076552417233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (271014984520259207242867729184464759076552417233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (271014984520259207242867729184464759076552417233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38877939701620795141946941233768726473104115867263 : Int) * 271014984520259207242867729184464759076552417233125 = (38877939701620795141946941233768726473104115867263 : Int) * 271014984520259207242867729184464759076552417233125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH4)) = q11EdgeS001G035082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P00LogY ^ 2) 3 2 q11EdgeS001G035082P00LogH4 q11EdgeS001G035082P00LogH3 q11EdgeS001G035082P00LogH4_exact hBridge32
theorem q11EdgeS001G035082P00LogH2_exact : hsum (q11EdgeS001G035082P00LogY ^ 2) 2 4 = q11EdgeS001G035082P00LogH2 := by
  have hBridge1 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt2 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge6 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge8 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P00LogH2 = N3.frac (43747994334742561648918135721032893349041163150512787422899069939531565856) (217905307217644141637897626612588387742494767690505831358502597991615921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P00LogH3 = N3.frac (38877939701620795141946941233768726473104115867263) (271014984520259207242867729184464759076552417233125) := rfl
  have hInt19 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (271014984520259207242867729184464759076552417233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217905307217644141637897626612588387742494767690505831358502597991615921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30056382808974262855009 : Int) * (38877939701620795141946941233768726473104115867263 : Int) * (217905307217644141637897626612588387742494767690505831358502597991615921875 : Int) = (166932891213733321338610398515215800542209612411621151198550341208381481 : Int) * 5628239166271949541533025 * 271014984520259207242867729184464759076552417233125 := rfl
  have hBridge23 : ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH3) = N3.frac (166932891213733321338610398515215800542209612411621151198550341208381481) (217905307217644141637897626612588387742494767690505831358502597991615921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217905307217644141637897626612588387742494767690505831358502597991615921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217905307217644141637897626612588387742494767690505831358502597991615921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 217905307217644141637897626612588387742494767690505831358502597991615921875 + (166932891213733321338610398515215800542209612411621151198550341208381481 : Int) * 5) * (217905307217644141637897626612588387742494767690505831358502597991615921875 : Int) = (43747994334742561648918135721032893349041163150512787422899069939531565856 : Int) * 5 * 217905307217644141637897626612588387742494767690505831358502597991615921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH3)) = N3.frac (43747994334742561648918135721032893349041163150512787422899069939531565856) (217905307217644141637897626612588387742494767690505831358502597991615921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217905307217644141637897626612588387742494767690505831358502597991615921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217905307217644141637897626612588387742494767690505831358502597991615921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43747994334742561648918135721032893349041163150512787422899069939531565856 : Int) * 217905307217644141637897626612588387742494767690505831358502597991615921875 = (43747994334742561648918135721032893349041163150512787422899069939531565856 : Int) * 217905307217644141637897626612588387742494767690505831358502597991615921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH3)) = q11EdgeS001G035082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P00LogY ^ 2) 2 3 q11EdgeS001G035082P00LogH3 q11EdgeS001G035082P00LogH2 q11EdgeS001G035082P00LogH3_exact hBridge32
theorem q11EdgeS001G035082P00LogH1_exact : hsum (q11EdgeS001G035082P00LogY ^ 2) 1 5 = q11EdgeS001G035082P00LogH1 := by
  have hBridge1 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt2 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge6 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge8 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P00LogH1 = N3.frac (410122634671805357310351273631657461209257827399330262327476554175761965796598695444884004907113329) (1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P00LogH2 = N3.frac (43747994334742561648918135721032893349041163150512787422899069939531565856) (217905307217644141637897626612588387742494767690505831358502597991615921875) := rfl
  have hInt19 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217905307217644141637897626612588387742494767690505831358502597991615921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30056382808974262855009 : Int) * (43747994334742561648918135721032893349041163150512787422899069939531565856 : Int) * (1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 : Int) = (1314906464849859772911907032036164913282309612846032311445462984706722510910536995990942862972704 : Int) * 5628239166271949541533025 * 217905307217644141637897626612588387742494767690505831358502597991615921875 := rfl
  have hBridge23 : ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH2) = N3.frac (1314906464849859772911907032036164913282309612846032311445462984706722510910536995990942862972704) (1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 + (1314906464849859772911907032036164913282309612846032311445462984706722510910536995990942862972704 : Int) * 3) * (1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 : Int) = (410122634671805357310351273631657461209257827399330262327476554175761965796598695444884004907113329 : Int) * 3 * 1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH2)) = N3.frac (410122634671805357310351273631657461209257827399330262327476554175761965796598695444884004907113329) (1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (410122634671805357310351273631657461209257827399330262327476554175761965796598695444884004907113329 : Int) * 1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 = (410122634671805357310351273631657461209257827399330262327476554175761965796598695444884004907113329 : Int) * 1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH2)) = q11EdgeS001G035082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P00LogY ^ 2) 1 4 q11EdgeS001G035082P00LogH2 q11EdgeS001G035082P00LogH1 q11EdgeS001G035082P00LogH2_exact hBridge32
theorem q11EdgeS001G035082P00LogH0_exact : hsum (q11EdgeS001G035082P00LogY ^ 2) 0 6 = q11EdgeS001G035082P00LogH0 := by
  have hBridge1 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt2 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge6 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge8 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P00LogH0 = N3.frac (6914929805013455759873559808329752599395826416030783687102876952535721743960847589599546394231147798097472507342607803236836) (6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P00LogH1 = N3.frac (410122634671805357310351273631657461209257827399330262327476554175761965796598695444884004907113329) (1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875) := rfl
  have hInt19 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30056382808974262855009 : Int) * (410122634671805357310351273631657461209257827399330262327476554175761965796598695444884004907113329 : Int) * (6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 : Int) = (12326802906320882512744305320352977242751921831887129647837748415861112784046960368229827968649926272686890029764258314961 : Int) * 5628239166271949541533025 * 1226423184620866492612318099798863888887926553359452690048093273573165729857064475346679186132421875 := rfl
  have hBridge23 : ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH1) = N3.frac (12326802906320882512744305320352977242751921831887129647837748415861112784046960368229827968649926272686890029764258314961) (6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 + (12326802906320882512744305320352977242751921831887129647837748415861112784046960368229827968649926272686890029764258314961 : Int) * 1) * (6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 : Int) = (6914929805013455759873559808329752599395826416030783687102876952535721743960847589599546394231147798097472507342607803236836 : Int) * 1 * 6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH1)) = N3.frac (6914929805013455759873559808329752599395826416030783687102876952535721743960847589599546394231147798097472507342607803236836) (6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6914929805013455759873559808329752599395826416030783687102876952535721743960847589599546394231147798097472507342607803236836 : Int) * 6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 = (6914929805013455759873559808329752599395826416030783687102876952535721743960847589599546394231147798097472507342607803236836 : Int) * 6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P00LogY ^ 2) * q11EdgeS001G035082P00LogH1)) = q11EdgeS001G035082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P00LogY ^ 2) 0 5 q11EdgeS001G035082P00LogH1 q11EdgeS001G035082P00LogH0 q11EdgeS001G035082P00LogH1_exact hBridge32
theorem q11EdgeS001G035082P00LogP0_exact : (q11EdgeS001G035082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P00LogP0 := by
  have hBridge1 : q11EdgeS001G035082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082P00LogP1_exact : (q11EdgeS001G035082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P00LogP1 := by
  have hBridge1 : q11EdgeS001G035082P00LogP1 = N3.frac (30056382808974262855009) (5628239166271949541533025) := rfl
  have hBridge2 : q11EdgeS001G035082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt4 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge8 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge10 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30056382808974262855009 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 1 * 5628239166271949541533025 := rfl
  have hBridge15 : (q11EdgeS001G035082P00LogP0 * (q11EdgeS001G035082P00LogY ^ 2)) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30056382808974262855009 : Int) * 5628239166271949541533025 = (30056382808974262855009 : Int) * 5628239166271949541533025 := rfl
  have hBridge19 : (q11EdgeS001G035082P00LogP0 * (q11EdgeS001G035082P00LogY ^ 2)) = q11EdgeS001G035082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P00LogY ^ 2) 0 q11EdgeS001G035082P00LogP0 q11EdgeS001G035082P00LogP1 q11EdgeS001G035082P00LogP0_exact hBridge19
theorem q11EdgeS001G035082P00LogP2_exact : (q11EdgeS001G035082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P00LogP2 := by
  have hBridge1 : q11EdgeS001G035082P00LogP2 = N3.frac (903386147559603599516480196681194287756390081) (31677076112757569677737786528054322489467165650625) := rfl
  have hBridge2 : q11EdgeS001G035082P00LogP1 = N3.frac (30056382808974262855009) (5628239166271949541533025) := rfl
  have hBridge3 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt4 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge8 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge10 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge9.trans hBridge8
  have hInt11 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31677076112757569677737786528054322489467165650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30056382808974262855009 : Int) * (30056382808974262855009 : Int) * (31677076112757569677737786528054322489467165650625 : Int) = (903386147559603599516480196681194287756390081 : Int) * 5628239166271949541533025 * 5628239166271949541533025 := rfl
  have hBridge15 : (q11EdgeS001G035082P00LogP1 * (q11EdgeS001G035082P00LogY ^ 2)) = N3.frac (903386147559603599516480196681194287756390081) (31677076112757569677737786528054322489467165650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31677076112757569677737786528054322489467165650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31677076112757569677737786528054322489467165650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (903386147559603599516480196681194287756390081 : Int) * 31677076112757569677737786528054322489467165650625 = (903386147559603599516480196681194287756390081 : Int) * 31677076112757569677737786528054322489467165650625 := rfl
  have hBridge19 : (q11EdgeS001G035082P00LogP1 * (q11EdgeS001G035082P00LogY ^ 2)) = q11EdgeS001G035082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P00LogY ^ 2) 1 q11EdgeS001G035082P00LogP1 q11EdgeS001G035082P00LogP2 q11EdgeS001G035082P00LogP1_exact hBridge19
theorem q11EdgeS001G035082P00LogP3_exact : (q11EdgeS001G035082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P00LogP3 := by
  have hBridge1 : q11EdgeS001G035082P00LogP3 = N3.frac (27152519875375956351099053657062345695794197916079490341398548765729) (178286160450799752249188967228481408152950264474050225656956671084049390625) := rfl
  have hBridge2 : q11EdgeS001G035082P00LogP2 = N3.frac (903386147559603599516480196681194287756390081) (31677076112757569677737786528054322489467165650625) := rfl
  have hBridge3 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt4 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge8 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge10 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge9.trans hBridge8
  have hInt11 : (31677076112757569677737786528054322489467165650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178286160450799752249188967228481408152950264474050225656956671084049390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (903386147559603599516480196681194287756390081 : Int) * (30056382808974262855009 : Int) * (178286160450799752249188967228481408152950264474050225656956671084049390625 : Int) = (27152519875375956351099053657062345695794197916079490341398548765729 : Int) * 31677076112757569677737786528054322489467165650625 * 5628239166271949541533025 := rfl
  have hBridge15 : (q11EdgeS001G035082P00LogP2 * (q11EdgeS001G035082P00LogY ^ 2)) = N3.frac (27152519875375956351099053657062345695794197916079490341398548765729) (178286160450799752249188967228481408152950264474050225656956671084049390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178286160450799752249188967228481408152950264474050225656956671084049390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (178286160450799752249188967228481408152950264474050225656956671084049390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27152519875375956351099053657062345695794197916079490341398548765729 : Int) * 178286160450799752249188967228481408152950264474050225656956671084049390625 = (27152519875375956351099053657062345695794197916079490341398548765729 : Int) * 178286160450799752249188967228481408152950264474050225656956671084049390625 := rfl
  have hBridge19 : (q11EdgeS001G035082P00LogP2 * (q11EdgeS001G035082P00LogY ^ 2)) = q11EdgeS001G035082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P00LogY ^ 2) 2 q11EdgeS001G035082P00LogP2 q11EdgeS001G035082P00LogP3 q11EdgeS001G035082P00LogP2_exact hBridge19
theorem q11EdgeS001G035082P00LogP4_exact : (q11EdgeS001G035082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P00LogP4 := by
  have hBridge1 : q11EdgeS001G035082P00LogP4 = N3.frac (816106531602581888542204404355053744966109171464495998124030194246607325413460448635186561) (1003437151053436221228260263471797727271939907294097655493894496559862869883052752556373879562890625) := rfl
  have hBridge2 : q11EdgeS001G035082P00LogP3 = N3.frac (27152519875375956351099053657062345695794197916079490341398548765729) (178286160450799752249188967228481408152950264474050225656956671084049390625) := rfl
  have hBridge3 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt4 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge8 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge10 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge9.trans hBridge8
  have hInt11 : (178286160450799752249188967228481408152950264474050225656956671084049390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003437151053436221228260263471797727271939907294097655493894496559862869883052752556373879562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27152519875375956351099053657062345695794197916079490341398548765729 : Int) * (30056382808974262855009 : Int) * (1003437151053436221228260263471797727271939907294097655493894496559862869883052752556373879562890625 : Int) = (816106531602581888542204404355053744966109171464495998124030194246607325413460448635186561 : Int) * 178286160450799752249188967228481408152950264474050225656956671084049390625 * 5628239166271949541533025 := rfl
  have hBridge15 : (q11EdgeS001G035082P00LogP3 * (q11EdgeS001G035082P00LogY ^ 2)) = N3.frac (816106531602581888542204404355053744966109171464495998124030194246607325413460448635186561) (1003437151053436221228260263471797727271939907294097655493894496559862869883052752556373879562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003437151053436221228260263471797727271939907294097655493894496559862869883052752556373879562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003437151053436221228260263471797727271939907294097655493894496559862869883052752556373879562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (816106531602581888542204404355053744966109171464495998124030194246607325413460448635186561 : Int) * 1003437151053436221228260263471797727271939907294097655493894496559862869883052752556373879562890625 = (816106531602581888542204404355053744966109171464495998124030194246607325413460448635186561 : Int) * 1003437151053436221228260263471797727271939907294097655493894496559862869883052752556373879562890625 := rfl
  have hBridge19 : (q11EdgeS001G035082P00LogP3 * (q11EdgeS001G035082P00LogY ^ 2)) = q11EdgeS001G035082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P00LogY ^ 2) 3 q11EdgeS001G035082P00LogP3 q11EdgeS001G035082P00LogP4 q11EdgeS001G035082P00LogP3_exact hBridge19
theorem q11EdgeS001G035082P00LogP5_exact : (q11EdgeS001G035082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P00LogP5 := by
  have hBridge1 : q11EdgeS001G035082P00LogP5 = N3.frac (24529210326751453242662708756365960796092789178744920583737280766838201693020014618816039913958662144415208334049) (5647584274451292172386121775189508781761606404344551728826850257916249607326473242098349917851134622402097323255962900390625) := rfl
  have hBridge2 : q11EdgeS001G035082P00LogP4 = N3.frac (816106531602581888542204404355053744966109171464495998124030194246607325413460448635186561) (1003437151053436221228260263471797727271939907294097655493894496559862869883052752556373879562890625) := rfl
  have hBridge3 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt4 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge8 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge10 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge9.trans hBridge8
  have hInt11 : (1003437151053436221228260263471797727271939907294097655493894496559862869883052752556373879562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5647584274451292172386121775189508781761606404344551728826850257916249607326473242098349917851134622402097323255962900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (816106531602581888542204404355053744966109171464495998124030194246607325413460448635186561 : Int) * (30056382808974262855009 : Int) * (5647584274451292172386121775189508781761606404344551728826850257916249607326473242098349917851134622402097323255962900390625 : Int) = (24529210326751453242662708756365960796092789178744920583737280766838201693020014618816039913958662144415208334049 : Int) * 1003437151053436221228260263471797727271939907294097655493894496559862869883052752556373879562890625 * 5628239166271949541533025 := rfl
  have hBridge15 : (q11EdgeS001G035082P00LogP4 * (q11EdgeS001G035082P00LogY ^ 2)) = N3.frac (24529210326751453242662708756365960796092789178744920583737280766838201693020014618816039913958662144415208334049) (5647584274451292172386121775189508781761606404344551728826850257916249607326473242098349917851134622402097323255962900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5647584274451292172386121775189508781761606404344551728826850257916249607326473242098349917851134622402097323255962900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5647584274451292172386121775189508781761606404344551728826850257916249607326473242098349917851134622402097323255962900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24529210326751453242662708756365960796092789178744920583737280766838201693020014618816039913958662144415208334049 : Int) * 5647584274451292172386121775189508781761606404344551728826850257916249607326473242098349917851134622402097323255962900390625 = (24529210326751453242662708756365960796092789178744920583737280766838201693020014618816039913958662144415208334049 : Int) * 5647584274451292172386121775189508781761606404344551728826850257916249607326473242098349917851134622402097323255962900390625 := rfl
  have hBridge19 : (q11EdgeS001G035082P00LogP4 * (q11EdgeS001G035082P00LogY ^ 2)) = q11EdgeS001G035082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P00LogY ^ 2) 4 q11EdgeS001G035082P00LogP4 q11EdgeS001G035082P00LogP5 q11EdgeS001G035082P00LogP4_exact hBridge19
theorem q11EdgeS001G035082P00LogP6_exact : (q11EdgeS001G035082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P00LogP6 := by
  have hBridge1 : q11EdgeS001G035082P00LogP6 = N3.frac (737259335582686340215840408212085266142279867013623997327728496776333635898813272220300152214455563998018345877272695765842109324901441) (31785955008288313718138944790993739099530624300444364550378931356202410669160964805708606613905259976228581887147032755624137986221518814433837890625) := rfl
  have hBridge2 : q11EdgeS001G035082P00LogP5 = N3.frac (24529210326751453242662708756365960796092789178744920583737280766838201693020014618816039913958662144415208334049) (5647584274451292172386121775189508781761606404344551728826850257916249607326473242098349917851134622402097323255962900390625) := rfl
  have hBridge3 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hInt4 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge8 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge10 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge9.trans hBridge8
  have hInt11 : (5647584274451292172386121775189508781761606404344551728826850257916249607326473242098349917851134622402097323255962900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31785955008288313718138944790993739099530624300444364550378931356202410669160964805708606613905259976228581887147032755624137986221518814433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24529210326751453242662708756365960796092789178744920583737280766838201693020014618816039913958662144415208334049 : Int) * (30056382808974262855009 : Int) * (31785955008288313718138944790993739099530624300444364550378931356202410669160964805708606613905259976228581887147032755624137986221518814433837890625 : Int) = (737259335582686340215840408212085266142279867013623997327728496776333635898813272220300152214455563998018345877272695765842109324901441 : Int) * 5647584274451292172386121775189508781761606404344551728826850257916249607326473242098349917851134622402097323255962900390625 * 5628239166271949541533025 := rfl
  have hBridge15 : (q11EdgeS001G035082P00LogP5 * (q11EdgeS001G035082P00LogY ^ 2)) = N3.frac (737259335582686340215840408212085266142279867013623997327728496776333635898813272220300152214455563998018345877272695765842109324901441) (31785955008288313718138944790993739099530624300444364550378931356202410669160964805708606613905259976228581887147032755624137986221518814433837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31785955008288313718138944790993739099530624300444364550378931356202410669160964805708606613905259976228581887147032755624137986221518814433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31785955008288313718138944790993739099530624300444364550378931356202410669160964805708606613905259976228581887147032755624137986221518814433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (737259335582686340215840408212085266142279867013623997327728496776333635898813272220300152214455563998018345877272695765842109324901441 : Int) * 31785955008288313718138944790993739099530624300444364550378931356202410669160964805708606613905259976228581887147032755624137986221518814433837890625 = (737259335582686340215840408212085266142279867013623997327728496776333635898813272220300152214455563998018345877272695765842109324901441 : Int) * 31785955008288313718138944790993739099530624300444364550378931356202410669160964805708606613905259976228581887147032755624137986221518814433837890625 := rfl
  have hBridge19 : (q11EdgeS001G035082P00LogP5 * (q11EdgeS001G035082P00LogY ^ 2)) = q11EdgeS001G035082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P00LogY ^ 2) 5 q11EdgeS001G035082P00LogP5 q11EdgeS001G035082P00LogP6 q11EdgeS001G035082P00LogP5_exact hBridge19
def q11EdgeS001G035082P00LogPositive : QI := ⟨((1685232279197 : Rat) / 1099511627776), ((1685232279199 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082P00LogPositive_exact : logPos q11EdgeS001G035082P00LogArgument q11EdgeS001G035082P00LogK = q11EdgeS001G035082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082P00LogArgument q11EdgeS001G035082P00LogK q11EdgeS001G035082P00LogDown q11EdgeS001G035082P00LogUp q11EdgeS001G035082P00LogY q11EdgeS001G035082P00LogH0 q11EdgeS001G035082P00LogP6 q11EdgeS001G035082P00LogPositive
    q11EdgeS001G035082P00LogDown_exact q11EdgeS001G035082P00LogUp_exact q11EdgeS001G035082P00LogY_exact q11EdgeS001G035082P00LogH0_exact q11EdgeS001G035082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P00LogDown = N3.frac (1272879395279) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G035082P00LogUp = N3.frac (79554962205) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G035082P00LogY = N3.frac (173367767503) (2372391023055) := rfl
  have hBridge7 : q11EdgeS001G035082P00LogH0 = N3.frac (6914929805013455759873559808329752599395826416030783687102876952535721743960847589599546394231147798097472507342607803236836) (6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875) := rfl
  have hBridge8 : q11EdgeS001G035082P00LogP6 = N3.frac (737259335582686340215840408212085266142279867013623997327728496776333635898813272220300152214455563998018345877272695765842109324901441) (31785955008288313718138944790993739099530624300444364550378931356202410669160964805708606613905259976228581887147032755624137986221518814433837890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1272879395279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272879395278 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2372391023055 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2372391023054 rfl
  have hInt15 : (0 : Int) * 2372391023055 ≤ (173367767503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173367767503 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G035082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (173367767503 : Int) * (6914929805013455759873559808329752599395826416030783687102876952535721743960847589599546394231147798097472507342607803236836 : Int) * (16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125 : Int) = (1198825942735137921964335513527477791409565532362970658356536671149630173609305919248512120149327611901392999384907689997277354493340508 : Int) * 2372391023055 * 6902603002107134877360815503009399622153074494198896557455039204119860631176800629231316566262497871824785617312843544921875 := rfl
  have hBridge21 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogH0) = N3.frac (1198825942735137921964335513527477791409565532362970658356536671149630173609305919248512120149327611901392999384907689997277354493340508) (16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1198825942735137921964335513527477791409565532362970658356536671149630173609305919248512120149327611901392999384907689997277354493340508 : Int) * (16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125 : Int) = (2397651885470275843928671027054955582819131064725941316713073342299260347218611838497024240298655223802785998769815379994554708986681016 : Int) * 1 * 16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogH0)) = N3.frac (2397651885470275843928671027054955582819131064725941316713073342299260347218611838497024240298655223802785998769815379994554708986681016) (16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31785955008288313718138944790993739099530624300444364550378931356202410669160964805708606613905259976228581887147032755624137986221518814433837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (75408714320893313586176442143343799852435212254434049706782848048058655667068028433885890548981239103850670363780591594322744522184556514030623373949866943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173367767503 : Int) * (737259335582686340215840408212085266142279867013623997327728496776333635898813272220300152214455563998018345877272695765842109324901441 : Int) * (75408714320893313586176442143343799852435212254434049706782848048058655667068028433885890548981239103850670363780591594322744522184556514030623373949866943359375 : Int) = (127817005080715420462713778728665410335366653702775724102175127324227094781264113811899645385991242814933181740779651291262567338446621311677671823 : Int) * 2372391023055 * 31785955008288313718138944790993739099530624300444364550378931356202410669160964805708606613905259976228581887147032755624137986221518814433837890625 := rfl
  have hBridge31 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogP6) = N3.frac (127817005080715420462713778728665410335366653702775724102175127324227094781264113811899645385991242814933181740779651291262567338446621311677671823) (75408714320893313586176442143343799852435212254434049706782848048058655667068028433885890548981239103850670363780591594322744522184556514030623373949866943359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2372391023055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (173367767503 : Int) * (173367767503 : Int) * (5628239166271949541533025 : Int) = (30056382808974262855009 : Int) * 2372391023055 * 2372391023055 := rfl
  have hBridge36 : (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) = N3.frac (30056382808974262855009) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G035082P00LogY ^ 2) = (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogY) := pow_two q11EdgeS001G035082P00LogY
  have hBridge38 : (q11EdgeS001G035082P00LogY ^ 2) = N3.frac (30056382808974262855009) (5628239166271949541533025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5628239166271949541533025 - (30056382808974262855009 : Int) * 1) * (5628239166271949541533025 : Int) = (5598182783462975278678016 : Int) * 1 * 5628239166271949541533025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G035082P00LogY ^ 2)) = N3.frac (5598182783462975278678016) (5628239166271949541533025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (75408714320893313586176442143343799852435212254434049706782848048058655667068028433885890548981239103850670363780591594322744522184556514030623373949866943359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5628239166271949541533025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75006010541291380091024012462901889813583792779137077242588045049614045103573172379400895482123186396965983700061121204705803812649502067306079138611200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5598182783462975278678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (127817005080715420462713778728665410335366653702775724102175127324227094781264113811899645385991242814933181740779651291262567338446621311677671823 : Int) * 5628239166271949541533025 * (75006010541291380091024012462901889813583792779137077242588045049614045103573172379400895482123186396965983700061121204705803812649502067306079138611200000000000 : Int) = (127817005080715420462713778728665410335366653702775724102175127324227094781264113811899645385991242814933181740779651291262567338446621311677671823 : Int) * 75408714320893313586176442143343799852435212254434049706782848048058655667068028433885890548981239103850670363780591594322744522184556514030623373949866943359375 * (5598182783462975278678016 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogP6) / ((1 : Rat) - (q11EdgeS001G035082P00LogY ^ 2))) = N3.frac (127817005080715420462713778728665410335366653702775724102175127324227094781264113811899645385991242814933181740779651291262567338446621311677671823) (75006010541291380091024012462901889813583792779137077242588045049614045103573172379400895482123186396965983700061121204705803812649502067306079138611200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75006010541291380091024012462901889813583792779137077242588045049614045103573172379400895482123186396965983700061121204705803812649502067306079138611200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37503005270645690045512006231450944906791896389568538621294022524807022551786586189700447741061593198482991850030560602352901906324751033653039569305600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (127817005080715420462713778728665410335366653702775724102175127324227094781264113811899645385991242814933181740779651291262567338446621311677671823 : Int) * (37503005270645690045512006231450944906791896389568538621294022524807022551786586189700447741061593198482991850030560602352901906324751033653039569305600000000000 : Int) = (127817005080715420462713778728665410335366653702775724102175127324227094781264113811899645385991242814933181740779651291262567338446621311677671823 : Int) * 1 * 75006010541291380091024012462901889813583792779137077242588045049614045103573172379400895482123186396965983700061121204705803812649502067306079138611200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogP6) / ((1 : Rat) - (q11EdgeS001G035082P00LogY ^ 2)))) = N3.frac (127817005080715420462713778728665410335366653702775724102175127324227094781264113811899645385991242814933181740779651291262567338446621311677671823) (37503005270645690045512006231450944906791896389568538621294022524807022551786586189700447741061593198482991850030560602352901906324751033653039569305600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G035082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G035082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G035082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G035082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((79554962205 : Int) * 1099511627776 - (1272879395279 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G035082P00LogUp - q11EdgeS001G035082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1272879395279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1272879395279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1272879395279 : Int) = (1 : Int) * 1099511627776 * (1272879395279 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G035082P00LogUp - q11EdgeS001G035082P00LogDown) / q11EdgeS001G035082P00LogDown) = N3.frac (1) (1272879395279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37503005270645690045512006231450944906791896389568538621294022524807022551786586189700447741061593198482991850030560602352901906324751033653039569305600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (412533057977102590500632068545960393974710860285253924834234247772877248069652448086704925151677525183312910350336166625881920969572261370183435262361600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2397651885470275843928671027054955582819131064725941316713073342299260347218611838497024240298655223802785998769815379994554708986681016 : Int) * 37503005270645690045512006231450944906791896389568538621294022524807022551786586189700447741061593198482991850030560602352901906324751033653039569305600000000000 - (127817005080715420462713778728665410335366653702775724102175127324227094781264113811899645385991242814933181740779651291262567338446621311677671823 : Int) * 16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125) * (412533057977102590500632068545960393974710860285253924834234247772877248069652448086704925151677525183312910350336166625881920969572261370183435262361600000000000 : Int) = (60401220776896172382102499208773408395822089551456459751748728371518460687102331385061784647498321646176043658783524499980133132905518665165616825782633382459099 : Int) * 16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125 * 37503005270645690045512006231450944906791896389568538621294022524807022551786586189700447741061593198482991850030560602352901906324751033653039569305600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogP6) / ((1 : Rat) - (q11EdgeS001G035082P00LogY ^ 2))))) = N3.frac (60401220776896172382102499208773408395822089551456459751748728371518460687102331385061784647498321646176043658783524499980133132905518665165616825782633382459099) (412533057977102590500632068545960393974710860285253924834234247772877248069652448086704925151677525183312910350336166625881920969572261370183435262361600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G035082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (412533057977102590500632068545960393974710860285253924834234247772877248069652448086704925151677525183312910350336166625881920969572261370183435262361600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4028643144307642485357735044394144472409285744973182859709318825907004375680199688346727784684350831868290140140001627205878134468479114943197609984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((60401220776896172382102499208773408395822089551456459751748728371518460687102331385061784647498321646176043658783524499980133132905518665165616825782633382459099 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 412533057977102590500632068545960393974710860285253924834234247772877248069652448086704925151677525183312910350336166625881920969572261370183435262361600000000000) * (4028643144307642485357735044394144472409285744973182859709318825907004375680199688346727784684350831868290140140001627205878134468479114943197609984000000000000000000000 : Int) = (6174740945567367229706817700656533598226785448973099191292823560794322883449867138176715091724746652955356370931543856054296909976362484870349085601124607569308675510531 : Int) * 412533057977102590500632068545960393974710860285253924834234247772877248069652448086704925151677525183312910350336166625881920969572261370183435262361600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogP6) / ((1 : Rat) - (q11EdgeS001G035082P00LogY ^ 2))))) + ((q11EdgeS001G035082P00LogK : Rat) * L2.lo)) = N3.frac (6174740945567367229706817700656533598226785448973099191292823560794322883449867138176715091724746652955356370931543856054296909976362484870349085601124607569308675510531) (4028643144307642485357735044394144472409285744973182859709318825907004375680199688346727784684350831868290140140001627205878134468479114943197609984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37503005270645690045512006231450944906791896389568538621294022524807022551786586189700447741061593198482991850030560602352901906324751033653039569305600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (82506611595420518100126413709192078794942172057050784966846849554575449613930489617340985030335505036662582070067233325176384193914452274036687052472320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2397651885470275843928671027054955582819131064725941316713073342299260347218611838497024240298655223802785998769815379994554708986681016 : Int) * 37503005270645690045512006231450944906791896389568538621294022524807022551786586189700447741061593198482991850030560602352901906324751033653039569305600000000000 + (127817005080715420462713778728665410335366653702775724102175127324227094781264113811899645385991242814933181740779651291262567338446621311677671823 : Int) * 16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125) * (82506611595420518100126413709192078794942172057050784966846849554575449613930489617340985030335505036662582070067233325176384193914452274036687052472320000000000 : Int) = (12080244155379796871242854989604717619790824038096767563626037887489741707980692876229394491600436687674907093225090605995686057046785288329412530290298058247841 : Int) * 16375673397911460032416897049553574000881062841106146866592878044627049133641548073363850846880057023818163410362866617528359881298828125 * 37503005270645690045512006231450944906791896389568538621294022524807022551786586189700447741061593198482991850030560602352901906324751033653039569305600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogP6) / ((1 : Rat) - (q11EdgeS001G035082P00LogY ^ 2))))) = N3.frac (12080244155379796871242854989604717619790824038096767563626037887489741707980692876229394491600436687674907093225090605995686057046785288329412530290298058247841) (82506611595420518100126413709192078794942172057050784966846849554575449613930489617340985030335505036662582070067233325176384193914452274036687052472320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (82506611595420518100126413709192078794942172057050784966846849554575449613930489617340985030335505036662582070067233325176384193914452274036687052472320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1272879395279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (82506611595420518100126413709192078794942172057050784966846849554575449613930489617340985030335505036662582070067233325176384193914452274036687052472320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((12080244155379796871242854989604717619790824038096767563626037887489741707980692876229394491600436687674907093225090605995686057046785288329412530290298058247841 : Int) * 1272879395279 + (1 : Int) * 82506611595420518100126413709192078794942172057050784966846849554575449613930489617340985030335505036662582070067233325176384193914452274036687052472320000000000) * (82506611595420518100126413709192078794942172057050784966846849554575449613930489617340985030335505036662582070067233325176384193914452274036687052472320000000000 : Int) = (12080244155444615747172051762969000505319470020878545520571389127918214394094864415778965588305172527200154656690534645069952277236056329802362001440378058247841 : Int) * 82506611595420518100126413709192078794942172057050784966846849554575449613930489617340985030335505036662582070067233325176384193914452274036687052472320000000000 * 1272879395279 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogP6) / ((1 : Rat) - (q11EdgeS001G035082P00LogY ^ 2))))) + ((q11EdgeS001G035082P00LogUp - q11EdgeS001G035082P00LogDown) / q11EdgeS001G035082P00LogDown)) = N3.frac (12080244155444615747172051762969000505319470020878545520571389127918214394094864415778965588305172527200154656690534645069952277236056329802362001440378058247841) (82506611595420518100126413709192078794942172057050784966846849554575449613930489617340985030335505036662582070067233325176384193914452274036687052472320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G035082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (82506611595420518100126413709192078794942172057050784966846849554575449613930489617340985030335505036662582070067233325176384193914452274036687052472320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4028643144307642485357735044394144472409285744973182859709318825907004375680199688346727784684350831868290140140001627205878134468479114943197609984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((12080244155444615747172051762969000505319470020878545520571389127918214394094864415778965588305172527200154656690534645069952277236056329802362001440378058247841 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 82506611595420518100126413709192078794942172057050784966846849554575449613930489617340985030335505036662582070067233325176384193914452274036687052472320000000000) * (4028643144307642485357735044394144472409285744973182859709318825907004375680199688346727784684350831868290140140001627205878134468479114943197609984000000000000000000000 : Int) = (6174740945570559674575790608098191794630853072899155720971120816542790843733465372447992413894344757310806951741822213239221266167528845388883822157358996549000793386749 : Int) * 82506611595420518100126413709192078794942172057050784966846849554575449613930489617340985030335505036662582070067233325176384193914452274036687052472320000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogP6) / ((1 : Rat) - (q11EdgeS001G035082P00LogY ^ 2))))) + ((q11EdgeS001G035082P00LogUp - q11EdgeS001G035082P00LogDown) / q11EdgeS001G035082P00LogDown)) + ((q11EdgeS001G035082P00LogK : Rat) * L2.hi)) = N3.frac (6174740945570559674575790608098191794630853072899155720971120816542790843733465372447992413894344757310806951741822213239221266167528845388883822157358996549000793386749) (4028643144307642485357735044394144472409285744973182859709318825907004375680199688346727784684350831868290140140001627205878134468479114943197609984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4028643144307642485357735044394144472409285744973182859709318825907004375680199688346727784684350831868290140140001627205878134468479114943197609984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1685232279197 : Int) * 4028643144307642485357735044394144472409285744973182859709318825907004375680199688346727784684350831868290140140001627205878134468479114943197609984000000000000000000000 ≤ (6174740945567367229706817700656533598226785448973099191292823560794322883449867138176715091724746652955356370931543856054296909976362484870349085601124607569308675510531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2956432456457304535770693236767558376324243142491973312529414327494389610965577862326118124390109881696355747541096821175744393299445962146278021891792549582527640109056 rfl
  have hInt114 : (6174740945567367229706817700656533598226785448973099191292823560794322883449867138176715091724746652955356370931543856054296909976362484870349085601124607569308675510531 : Int) * 1099511627776 < ((1685232279197 : Int)+1) * 4028643144307642485357735044394144472409285744973182859709318825907004375680199688346727784684350831868290140140001627205878134468479114943197609984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072210687850337949587041807626586096085042602481209547179904498412614764714621826020609660294240950171934392598904806030133741169033152796919588092207450417472359890943 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogP6) / ((1 : Rat) - (q11EdgeS001G035082P00LogY ^ 2))))) + ((q11EdgeS001G035082P00LogK : Rat) * L2.lo))) = N3.frac (1685232279197) 1099511627776 := root129_rdn_cert (1685232279197 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4028643144307642485357735044394144472409285744973182859709318825907004375680199688346727784684350831868290140140001627205878134468479114943197609984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1685232279199 : Int)-1) * 4028643144307642485357735044394144472409285744973182859709318825907004375680199688346727784684350831868290140140001627205878134468479114943197609984000000000000000000000 < (6174740945570559674575790608098191794630853072899155720971120816542790843733465372447992413894344757310806951741822213239221266167528845388883822157358996549000793386749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2437919566619202548833945473222116914433976204697059740811875731188998393296895835388573999291142454461851147460419117148014744578754456547685999957828882979848898740223 rfl
  have hInt118 : (6174740945570559674575790608098191794630853072899155720971120816542790843733465372447992413894344757310806951741822213239221266167528845388883822157358996549000793386749 : Int) * 1099511627776 ≤ (1685232279199 : Int) * 4028643144307642485357735044394144472409285744973182859709318825907004375680199688346727784684350831868290140140001627205878134468479114943197609984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1590723577688439936523789571172027557975309540276123118897443094718005982383303852958153785393208377406438992679582510057863389889724658395511610026171117020151101259776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogP6) / ((1 : Rat) - (q11EdgeS001G035082P00LogY ^ 2))))) + ((q11EdgeS001G035082P00LogUp - q11EdgeS001G035082P00LogDown) / q11EdgeS001G035082P00LogDown)) + ((q11EdgeS001G035082P00LogK : Rat) * L2.hi))) = N3.frac (1685232279199) 1099511627776 := root129_rup_cert (1685232279199 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G035082P00LogPositive.lo = N3.frac (1685232279197) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G035082P00LogPositive.hi = N3.frac (1685232279199) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1685232279197 : Int) * 1099511627776 = (1685232279197 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogP6) / ((1 : Rat) - (q11EdgeS001G035082P00LogY ^ 2))))) + ((q11EdgeS001G035082P00LogK : Rat) * L2.lo))) = q11EdgeS001G035082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1685232279199 : Int) * 1099511627776 = (1685232279199 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G035082P00LogY * q11EdgeS001G035082P00LogP6) / ((1 : Rat) - (q11EdgeS001G035082P00LogY ^ 2))))) + ((q11EdgeS001G035082P00LogUp - q11EdgeS001G035082P00LogDown) / q11EdgeS001G035082P00LogDown)) + ((q11EdgeS001G035082P00LogK : Rat) * L2.hi))) = q11EdgeS001G035082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G035082P00LogValue : QI := ⟨((1685232279197 : Rat) / 1099511627776), ((1685232279199 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082P00LogValue_exact : logI q11EdgeS001G035082P00LogArgument = q11EdgeS001G035082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082P00LogArgument q11EdgeS001G035082P00LogK q11EdgeS001G035082P00LogPositive q11EdgeS001G035082P00LogValue q11EdgeS001G035082P00LogK_exact q11EdgeS001G035082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P00LogArgument = N3.frac (116547163306613816902523845851569907434616241) (25168323431725661139517896296541306025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt7 : (0 : Int) * 25168323431725661139517896296541306025000000 < (116547163306613816902523845851569907434616241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116547163306613816902523845851569907434616240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P00LogPositive.lo = N3.frac (1685232279197) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G035082P00LogPositive.hi = N3.frac (1685232279199) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G035082P00LogValue.lo = N3.frac (1685232279197) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G035082P00LogValue.hi = N3.frac (1685232279199) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1685232279197 : Int) * 1099511627776 = (1685232279197 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G035082P00LogPositive.lo = q11EdgeS001G035082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1685232279199 : Int) * 1099511627776 = (1685232279199 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G035082P00LogPositive.hi = q11EdgeS001G035082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082P00AtanMagnitude : Rat := ((10775274997028198795079 : Rat) / 663786144050000000000)
def q11EdgeS001G035082P00AtanReduced : Rat := ((663786144050000000000 : Rat) / 10775274997028198795079)
def q11EdgeS001G035082P00AtanRatio : Rat := ((663786144050000000000 : Rat) / 10775274997028198795079)
def q11EdgeS001G035082P00AtanDown : Rat := ((67732896277 : Rat) / 1099511627776)
def q11EdgeS001G035082P00AtanUp : Rat := ((33866448139 : Rat) / 549755813888)
def q11EdgeS001G035082P00AtanIndex : Nat := 0
theorem q11EdgeS001G035082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082P00AtanArgument = q11EdgeS001G035082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082P00AtanArgument = N3.frac (10775274997028198795079) (663786144050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (0 : Int) * 663786144050000000000 ≤ (10775274997028198795079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10775274997028198795079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082P00AtanMagnitude = N3.frac (10775274997028198795079) (663786144050000000000) := rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10775274997028198795079 : Int) * 663786144050000000000 = (10775274997028198795079 : Int) * 663786144050000000000 := rfl
  have hBridge11 : q11EdgeS001G035082P00AtanArgument = q11EdgeS001G035082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082P00AtanMagnitude = q11EdgeS001G035082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G035082P00AtanMagnitude = N3.frac (10775274997028198795079) (663786144050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (1 : Int) * 663786144050000000000 < (10775274997028198795079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10111488852978198795078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10775274997028198795079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10775274997028198795079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 663786144050000000000 * (10775274997028198795079 : Int) = (663786144050000000000 : Int) * 1 * (10775274997028198795079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082P00AtanMagnitude) = N3.frac (663786144050000000000) (10775274997028198795079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082P00AtanReduced = N3.frac (663786144050000000000) (10775274997028198795079) := rfl
  have hInt14 : (10775274997028198795079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10775274997028198795079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (663786144050000000000 : Int) * 10775274997028198795079 = (663786144050000000000 : Int) * 10775274997028198795079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082P00AtanMagnitude) = q11EdgeS001G035082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082P00AtanIndex_exact : atIdx q11EdgeS001G035082P00AtanReduced = q11EdgeS001G035082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G035082P00AtanReduced = N3.frac (663786144050000000000) (10775274997028198795079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10775274997028198795079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10775274997028198795078 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (663786144050000000000 : Int) * 8 < (1 : Int) * 10775274997028198795079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5464985844628198795078 rfl
  have hBridge13 : q11EdgeS001G035082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082P00AtanIndex]
theorem q11EdgeS001G035082P00AtanRatio_exact : (q11EdgeS001G035082P00AtanReduced - (q11EdgeS001G035082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082P00AtanReduced * ((q11EdgeS001G035082P00AtanIndex : Rat) / 4)) = q11EdgeS001G035082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G035082P00AtanReduced = N3.frac (663786144050000000000) (10775274997028198795079) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10775274997028198795079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10775274997028198795079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((663786144050000000000 : Int) * 1 - (0 : Int) * 10775274997028198795079) * (10775274997028198795079 : Int) = (663786144050000000000 : Int) * 10775274997028198795079 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082P00AtanReduced - ((q11EdgeS001G035082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (663786144050000000000) (10775274997028198795079) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10775274997028198795079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663786144050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10775274997028198795079 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082P00AtanReduced * ((q11EdgeS001G035082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082P00AtanReduced * ((q11EdgeS001G035082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10775274997028198795079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10775274997028198795079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663786144050000000000 : Int) * 1 * (10775274997028198795079 : Int) = (663786144050000000000 : Int) * 10775274997028198795079 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P00AtanReduced - ((q11EdgeS001G035082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P00AtanReduced * ((q11EdgeS001G035082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663786144050000000000) (10775274997028198795079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082P00AtanRatio = N3.frac (663786144050000000000) (10775274997028198795079) := rfl
  have hInt35 : (10775274997028198795079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10775274997028198795079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663786144050000000000 : Int) * 10775274997028198795079 = (663786144050000000000 : Int) * 10775274997028198795079 := rfl
  have hBridge38 : ((q11EdgeS001G035082P00AtanReduced - ((q11EdgeS001G035082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P00AtanReduced * ((q11EdgeS001G035082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082P00AtanDown_exact : rdn q11EdgeS001G035082P00AtanRatio = q11EdgeS001G035082P00AtanDown := by
  have hBridge1 : q11EdgeS001G035082P00AtanRatio = N3.frac (663786144050000000000) (10775274997028198795079) := rfl
  have hInt2 : 0 < (10775274997028198795079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67732896277 : Int) * 10775274997028198795079 ≤ (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9707444901577714979117 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 < ((67732896277 : Int)+1) * 10775274997028198795079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067830095450483815961 rfl
  have hBridge5 : (rdn q11EdgeS001G035082P00AtanRatio) = N3.frac (67732896277) 1099511627776 := root129_rdn_cert (67732896277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67732896277 : Int) * 1099511627776 = (67732896277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082P00AtanRatio) = q11EdgeS001G035082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082P00AtanUp_exact : rup q11EdgeS001G035082P00AtanRatio = q11EdgeS001G035082P00AtanUp := by
  have hBridge1 : q11EdgeS001G035082P00AtanRatio = N3.frac (663786144050000000000) (10775274997028198795079) := rfl
  have hInt2 : 0 < (10775274997028198795079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67732896278 : Int)-1) * 10775274997028198795079 < (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9707444901577714979116 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 ≤ (67732896278 : Int) * 10775274997028198795079 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1067830095450483815962 rfl
  have hBridge5 : (rup q11EdgeS001G035082P00AtanRatio) = N3.frac (67732896278) 1099511627776 := root129_rup_cert (67732896278 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P00AtanUp = N3.frac (33866448139) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67732896278 : Int) * 549755813888 = (33866448139 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082P00AtanRatio) = q11EdgeS001G035082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082P00AtanH0 : Rat := ((8936203263064491118497409040623935937213099082035635186005126635475678937197410684101106327178645694026338769081793790881853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G035082P00AtanH1 : Rat := ((2461462858254897173391124607564065498968363247046769388743510553572606443174100682969740502292922203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G035082P00AtanH2 : Rat := ((1221115808102216893124708610058166461633430953720598160784778610152169998413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G035082P00AtanH3 : Rat := ((144262927319607585207824556400010054396987552377999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G035082P00AtanH4 : Rat := ((13256894308618283357621375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G035082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P00AtanP1 : Rat := ((4587745238070840460729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G035082P00AtanP2 : Rat := ((21047406369441672616739409887880296991211441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G035082P00AtanP3 : Rat := ((96560138345147910230562964074715149269645034770926728944296000489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G035082P00AtanP4 : Rat := ((442993314880413890254342978075324115260369882574361183678570417958570249833192769296481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G035082P00AtanP5 : Rat := ((2032340470839835215009412098007635514652366964890193603589928132491744068412955633808259329081512119238394649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G035082P00AtanP6 : Rat := ((9323860317234103803676623194011824649080363171421375603830953176373551221465997131104240214994395438592879984637276523521488239121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G035082P00AtanH6_exact : hsum (-q11EdgeS001G035082P00AtanDown ^ 2) 6 0 = q11EdgeS001G035082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge8 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (-4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082P00AtanH5_exact : hsum (-q11EdgeS001G035082P00AtanDown ^ 2) 5 1 = q11EdgeS001G035082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge8 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (-4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4587745238070840460729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH6)) = q11EdgeS001G035082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P00AtanDown ^ 2) 5 0 q11EdgeS001G035082P00AtanH6 q11EdgeS001G035082P00AtanH5 q11EdgeS001G035082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4f5e3b35d4c565e : q11EdgeS001G035082P00AtanH4 = N3.frac (13256894308618283357621375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanH4_exact : hsum (-q11EdgeS001G035082P00AtanDown ^ 2) 4 2 = q11EdgeS001G035082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge8 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (-4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P00AtanH4 = N3.frac (13256894308618283357621375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4f5e3b35d4c565e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4587745238070840460729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4587745238070840460729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH5) = N3.frac (-4587745238070840460729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4587745238070840460729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13256894308618283357621375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH5)) = N3.frac (13256894308618283357621375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13256894308618283357621375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13256894308618283357621375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH5)) = q11EdgeS001G035082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P00AtanDown ^ 2) 4 1 q11EdgeS001G035082P00AtanH5 q11EdgeS001G035082P00AtanH4 q11EdgeS001G035082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b3aab7fba8e1b6eb : q11EdgeS001G035082P00AtanH3 = N3.frac (144262927319607585207824556400010054396987552377999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanH3_exact : hsum (-q11EdgeS001G035082P00AtanDown ^ 2) 3 3 = q11EdgeS001G035082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge8 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (-4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P00AtanH3 = N3.frac (144262927319607585207824556400010054396987552377999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3aab7fba8e1b6eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P00AtanH4 = N3.frac (13256894308618283357621375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4f5e3b35d4c565e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4587745238070840460729 : Int) * (13256894308618283357621375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-60819253735971956334320291271709221278538482375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH4) = N3.frac (-60819253735971956334320291271709221278538482375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-60819253735971956334320291271709221278538482375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144262927319607585207824556400010054396987552377999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH4)) = N3.frac (144262927319607585207824556400010054396987552377999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144262927319607585207824556400010054396987552377999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144262927319607585207824556400010054396987552377999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH4)) = q11EdgeS001G035082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P00AtanDown ^ 2) 3 2 q11EdgeS001G035082P00AtanH4 q11EdgeS001G035082P00AtanH3 q11EdgeS001G035082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_95aa7230a885ab0a : q11EdgeS001G035082P00AtanH2 = N3.frac (1221115808102216893124708610058166461633430953720598160784778610152169998413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanH2_exact : hsum (-q11EdgeS001G035082P00AtanDown ^ 2) 2 4 = q11EdgeS001G035082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge8 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (-4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P00AtanH2 = N3.frac (1221115808102216893124708610058166461633430953720598160784778610152169998413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95aa7230a885ab0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P00AtanH3 = N3.frac (144262927319607585207824556400010054396987552377999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3aab7fba8e1b6eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4587745238070840460729 : Int) * (144262927319607585207824556400010054396987552377999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-661841557840689455303311591335213967003077362841155438698897468723101271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH3) = N3.frac (-661841557840689455303311591335213967003077362841155438698897468723101271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-661841557840689455303311591335213967003077362841155438698897468723101271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221115808102216893124708610058166461633430953720598160784778610152169998413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH3)) = N3.frac (1221115808102216893124708610058166461633430953720598160784778610152169998413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221115808102216893124708610058166461633430953720598160784778610152169998413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221115808102216893124708610058166461633430953720598160784778610152169998413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH3)) = q11EdgeS001G035082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P00AtanDown ^ 2) 2 3 q11EdgeS001G035082P00AtanH3 q11EdgeS001G035082P00AtanH2 q11EdgeS001G035082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_54bb8d1cc5e398e5 : q11EdgeS001G035082P00AtanH1 = N3.frac (2461462858254897173391124607564065498968363247046769388743510553572606443174100682969740502292922203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanH1_exact : hsum (-q11EdgeS001G035082P00AtanDown ^ 2) 1 5 = q11EdgeS001G035082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge8 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (-4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P00AtanH1 = N3.frac (2461462858254897173391124607564065498968363247046769388743510553572606443174100682969740502292922203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54bb8d1cc5e398e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P00AtanH2 = N3.frac (1221115808102216893124708610058166461633430953720598160784778610152169998413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95aa7230a885ab0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4587745238070840460729 : Int) * (1221115808102216893124708610058166461633430953720598160784778610152169998413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5602168233753971775125463061767193397760476275164560545322503462057340102539152306780708118823077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH2) = N3.frac (-5602168233753971775125463061767193397760476275164560545322503462057340102539152306780708118823077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5602168233753971775125463061767193397760476275164560545322503462057340102539152306780708118823077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461462858254897173391124607564065498968363247046769388743510553572606443174100682969740502292922203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH2)) = N3.frac (2461462858254897173391124607564065498968363247046769388743510553572606443174100682969740502292922203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461462858254897173391124607564065498968363247046769388743510553572606443174100682969740502292922203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461462858254897173391124607564065498968363247046769388743510553572606443174100682969740502292922203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH2)) = q11EdgeS001G035082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P00AtanDown ^ 2) 1 4 q11EdgeS001G035082P00AtanH2 q11EdgeS001G035082P00AtanH1 q11EdgeS001G035082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a43f5971d7b15294 : q11EdgeS001G035082P00AtanH0 = N3.frac (8936203263064491118497409040623935937213099082035635186005126635475678937197410684101106327178645694026338769081793790881853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanH0_exact : hsum (-q11EdgeS001G035082P00AtanDown ^ 2) 0 6 = q11EdgeS001G035082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge8 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (-4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P00AtanH0 = N3.frac (8936203263064491118497409040623935937213099082035635186005126635475678937197410684101106327178645694026338769081793790881853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a43f5971d7b15294
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P00AtanH1 = N3.frac (2461462858254897173391124607564065498968363247046769388743510553572606443174100682969740502292922203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_54bb8d1cc5e398e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4587745238070840460729 : Int) * (2461462858254897173391124607564065498968363247046769388743510553572606443174100682969740502292922203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11292564506647144660350890366500207339331490117624285953108034937665073090944055290614821937031891899065721803776273665987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH1) = N3.frac (-11292564506647144660350890366500207339331490117624285953108034937665073090944055290614821937031891899065721803776273665987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11292564506647144660350890366500207339331490117624285953108034937665073090944055290614821937031891899065721803776273665987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936203263064491118497409040623935937213099082035635186005126635475678937197410684101106327178645694026338769081793790881853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH1)) = N3.frac (8936203263064491118497409040623935937213099082035635186005126635475678937197410684101106327178645694026338769081793790881853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936203263064491118497409040623935937213099082035635186005126635475678937197410684101106327178645694026338769081793790881853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936203263064491118497409040623935937213099082035635186005126635475678937197410684101106327178645694026338769081793790881853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P00AtanDown ^ 2)) * q11EdgeS001G035082P00AtanH1)) = q11EdgeS001G035082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P00AtanDown ^ 2) 0 5 q11EdgeS001G035082P00AtanH1 q11EdgeS001G035082P00AtanH0 q11EdgeS001G035082P00AtanH1_exact hBridge33
theorem q11EdgeS001G035082P00AtanP0_exact : (q11EdgeS001G035082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G035082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7a5325982dbe8f69 : q11EdgeS001G035082P00AtanP1 = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanP1_exact : (q11EdgeS001G035082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G035082P00AtanP1 = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a5325982dbe8f69
  have hBridge2 : q11EdgeS001G035082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge10 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4587745238070840460729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P00AtanP0 * (q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4587745238070840460729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4587745238070840460729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P00AtanP0 * (q11EdgeS001G035082P00AtanDown ^ 2)) = q11EdgeS001G035082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P00AtanDown ^ 2) 0 q11EdgeS001G035082P00AtanP0 q11EdgeS001G035082P00AtanP1 q11EdgeS001G035082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_638db355b100e287 : q11EdgeS001G035082P00AtanP2 = N3.frac (21047406369441672616739409887880296991211441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanP2_exact : (q11EdgeS001G035082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G035082P00AtanP2 = N3.frac (21047406369441672616739409887880296991211441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_638db355b100e287
  have hBridge2 : q11EdgeS001G035082P00AtanP1 = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a5325982dbe8f69
  have hBridge3 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge10 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4587745238070840460729 : Int) * (4587745238070840460729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21047406369441672616739409887880296991211441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P00AtanP1 * (q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (21047406369441672616739409887880296991211441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21047406369441672616739409887880296991211441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21047406369441672616739409887880296991211441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P00AtanP1 * (q11EdgeS001G035082P00AtanDown ^ 2)) = q11EdgeS001G035082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P00AtanDown ^ 2) 1 q11EdgeS001G035082P00AtanP1 q11EdgeS001G035082P00AtanP2 q11EdgeS001G035082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab3b2116eee32126 : q11EdgeS001G035082P00AtanP3 = N3.frac (96560138345147910230562964074715149269645034770926728944296000489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanP3_exact : (q11EdgeS001G035082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G035082P00AtanP3 = N3.frac (96560138345147910230562964074715149269645034770926728944296000489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab3b2116eee32126
  have hBridge2 : q11EdgeS001G035082P00AtanP2 = N3.frac (21047406369441672616739409887880296991211441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_638db355b100e287
  have hBridge3 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge10 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21047406369441672616739409887880296991211441 : Int) * (4587745238070840460729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (96560138345147910230562964074715149269645034770926728944296000489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P00AtanP2 * (q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (96560138345147910230562964074715149269645034770926728944296000489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96560138345147910230562964074715149269645034770926728944296000489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (96560138345147910230562964074715149269645034770926728944296000489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P00AtanP2 * (q11EdgeS001G035082P00AtanDown ^ 2)) = q11EdgeS001G035082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P00AtanDown ^ 2) 2 q11EdgeS001G035082P00AtanP2 q11EdgeS001G035082P00AtanP3 q11EdgeS001G035082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e8c239325d17fb7b : q11EdgeS001G035082P00AtanP4 = N3.frac (442993314880413890254342978075324115260369882574361183678570417958570249833192769296481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanP4_exact : (q11EdgeS001G035082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G035082P00AtanP4 = N3.frac (442993314880413890254342978075324115260369882574361183678570417958570249833192769296481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e8c239325d17fb7b
  have hBridge2 : q11EdgeS001G035082P00AtanP3 = N3.frac (96560138345147910230562964074715149269645034770926728944296000489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab3b2116eee32126
  have hBridge3 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge10 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96560138345147910230562964074715149269645034770926728944296000489 : Int) * (4587745238070840460729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (442993314880413890254342978075324115260369882574361183678570417958570249833192769296481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P00AtanP3 * (q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (442993314880413890254342978075324115260369882574361183678570417958570249833192769296481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (442993314880413890254342978075324115260369882574361183678570417958570249833192769296481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (442993314880413890254342978075324115260369882574361183678570417958570249833192769296481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P00AtanP3 * (q11EdgeS001G035082P00AtanDown ^ 2)) = q11EdgeS001G035082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P00AtanDown ^ 2) 3 q11EdgeS001G035082P00AtanP3 q11EdgeS001G035082P00AtanP4 q11EdgeS001G035082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_27e470d17aa1df7f : q11EdgeS001G035082P00AtanP5 = N3.frac (2032340470839835215009412098007635514652366964890193603589928132491744068412955633808259329081512119238394649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanP5_exact : (q11EdgeS001G035082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G035082P00AtanP5 = N3.frac (2032340470839835215009412098007635514652366964890193603589928132491744068412955633808259329081512119238394649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27e470d17aa1df7f
  have hBridge2 : q11EdgeS001G035082P00AtanP4 = N3.frac (442993314880413890254342978075324115260369882574361183678570417958570249833192769296481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e8c239325d17fb7b
  have hBridge3 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge10 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (442993314880413890254342978075324115260369882574361183678570417958570249833192769296481 : Int) * (4587745238070840460729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2032340470839835215009412098007635514652366964890193603589928132491744068412955633808259329081512119238394649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P00AtanP4 * (q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (2032340470839835215009412098007635514652366964890193603589928132491744068412955633808259329081512119238394649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2032340470839835215009412098007635514652366964890193603589928132491744068412955633808259329081512119238394649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2032340470839835215009412098007635514652366964890193603589928132491744068412955633808259329081512119238394649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P00AtanP4 * (q11EdgeS001G035082P00AtanDown ^ 2)) = q11EdgeS001G035082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P00AtanDown ^ 2) 4 q11EdgeS001G035082P00AtanP4 q11EdgeS001G035082P00AtanP5 q11EdgeS001G035082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3895807e3f3740b5 : q11EdgeS001G035082P00AtanP6 = N3.frac (9323860317234103803676623194011824649080363171421375603830953176373551221465997131104240214994395438592879984637276523521488239121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanP6_exact : (q11EdgeS001G035082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G035082P00AtanP6 = N3.frac (9323860317234103803676623194011824649080363171421375603830953176373551221465997131104240214994395438592879984637276523521488239121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3895807e3f3740b5
  have hBridge2 : q11EdgeS001G035082P00AtanP5 = N3.frac (2032340470839835215009412098007635514652366964890193603589928132491744068412955633808259329081512119238394649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27e470d17aa1df7f
  have hBridge3 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67732896277 : Int) * (67732896277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4587745238070840460729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P00AtanDown ^ 2) = (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanDown) := pow_two q11EdgeS001G035082P00AtanDown
  have hBridge10 : (q11EdgeS001G035082P00AtanDown ^ 2) = N3.frac (4587745238070840460729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2032340470839835215009412098007635514652366964890193603589928132491744068412955633808259329081512119238394649 : Int) * (4587745238070840460729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9323860317234103803676623194011824649080363171421375603830953176373551221465997131104240214994395438592879984637276523521488239121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P00AtanP5 * (q11EdgeS001G035082P00AtanDown ^ 2)) = N3.frac (9323860317234103803676623194011824649080363171421375603830953176373551221465997131104240214994395438592879984637276523521488239121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9323860317234103803676623194011824649080363171421375603830953176373551221465997131104240214994395438592879984637276523521488239121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9323860317234103803676623194011824649080363171421375603830953176373551221465997131104240214994395438592879984637276523521488239121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P00AtanP5 * (q11EdgeS001G035082P00AtanDown ^ 2)) = q11EdgeS001G035082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P00AtanDown ^ 2) 5 q11EdgeS001G035082P00AtanP5 q11EdgeS001G035082P00AtanP6 q11EdgeS001G035082P00AtanP5_exact hBridge19
def q11EdgeS001G035082P00AtanSeries : QI := ⟨((9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523 : Rat) / (45045 * 2 ^ 520)), ((9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G035082P00AtanShifted : QI := ⟨((9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523 : Rat) / (45045 * 2 ^ 520)), ((9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G035082P00AtanPositive : QI := ⟨((4450837630491845415300579298124235086428168129531974173853750758524573215271147928031889219741791795885836814283925783076631556202282154236407297080577843122935017241106936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4450837630494527596482281870221047349379066691463841556246332344426505615779977284685712143778595077772533483597934828838152742174623843228823807670513943767467669004277812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G035082P00AtanValue : QI := ⟨((1659461415059 : Rat) / 1099511627776), ((1659461415061 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7e3b7d4a78657319 : q11EdgeS001G035082P00AtanSeries.lo = N3.frac (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84b29528cf090d2c : q11EdgeS001G035082P00AtanSeries.hi = N3.frac (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanSeries_exact : atser q11EdgeS001G035082P00AtanRatio = q11EdgeS001G035082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082P00AtanRatio q11EdgeS001G035082P00AtanDown q11EdgeS001G035082P00AtanUp q11EdgeS001G035082P00AtanH0 q11EdgeS001G035082P00AtanP6 q11EdgeS001G035082P00AtanSeries
    q11EdgeS001G035082P00AtanDown_exact q11EdgeS001G035082P00AtanUp_exact q11EdgeS001G035082P00AtanH0_exact q11EdgeS001G035082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P00AtanDown = N3.frac (67732896277) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G035082P00AtanUp = N3.frac (33866448139) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G035082P00AtanH0 = N3.frac (8936203263064491118497409040623935937213099082035635186005126635475678937197410684101106327178645694026338769081793790881853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a43f5971d7b15294
  have hBridge7 : q11EdgeS001G035082P00AtanP6 = N3.frac (9323860317234103803676623194011824649080363171421375603830953176373551221465997131104240214994395438592879984637276523521488239121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3895807e3f3740b5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67732896277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67732896277 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (67732896277 : Int) * (8936203263064491118497409040623935937213099082035635186005126635475678937197410684101106327178645694026338769081793790881853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (605274928727336122090972722641823132198747624569243592071496844390924150009345814939191847839739634842818682352280993366903177610561281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanH0) = N3.frac (605274928727336122090972722641823132198747624569243592071496844390924150009345814939191847839739634842818682352280993366903177610561281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67732896277 : Int) * (9323860317234103803676623194011824649080363171421375603830953176373551221465997131104240214994395438592879984637276523521488239121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (631532063768453868461479890049615366467672162127374804434940195337353431889703039563463072957107566378533462830146004235448113681058066652517 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanP6) = N3.frac (631532063768453868461479890049615366467672162127374804434940195337353431889703039563463072957107566378533462830146004235448113681058066652517) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (631532063768453868461479890049615366467672162127374804434940195337353431889703039563463072957107566378533462830146004235448113681058066652517 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (631532063768453868461479890049615366467672162127374804434940195337353431889703039563463072957107566378533462830146004235448113681058066652517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanP6) / (13 : Rat)) = N3.frac (631532063768453868461479890049615366467672162127374804434940195337353431889703039563463072957107566378533462830146004235448113681058066652517) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((605274928727336122090972722641823132198747624569243592071496844390924150009345814939191847839739634842818682352280993366903177610561281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (631532063768453868461479890049615366467672162127374804434940195337353431889703039563463072957107566378533462830146004235448113681058066652517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanH0) - ((q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanP6) / (13 : Rat))) = N3.frac (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((605274928727336122090972722641823132198747624569243592071496844390924150009345814939191847839739634842818682352280993366903177610561281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (631532063768453868461479890049615366467672162127374804434940195337353431889703039563463072957107566378533462830146004235448113681058066652517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9512522360950456215273359743767399977191195017166425054157521015707067136609491841683766035796797898173080230405265563362540803152504354641768010072659974200333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanH0) + ((q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanP6) / (13 : Rat))) = N3.frac (9512522360950456215273359743767399977191195017166425054157521015707067136609491841683766035796797898173080230405265563362540803152504354641768010072659974200333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33866448139 : Int) * 1099511627776 - (67732896277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G035082P00AtanUp - q11EdgeS001G035082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9512522360950456215273359743767399977191195017166425054157521015707067136609491841683766035796797898173080230405265563362540803152504354641768010072659974200333 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanH0) + ((q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P00AtanUp - q11EdgeS001G035082P00AtanDown)) = N3.frac (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082P00AtanSeries.lo = N3.frac (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e3b7d4a78657319
  have hBridge52 : q11EdgeS001G035082P00AtanSeries.hi = N3.frac (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84b29528cf090d2c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanH0) - ((q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanP6) / (13 : Rat))) = q11EdgeS001G035082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanH0) + ((q11EdgeS001G035082P00AtanDown * q11EdgeS001G035082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P00AtanUp - q11EdgeS001G035082P00AtanDown)) = q11EdgeS001G035082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8ad165653a8096a3 : q11EdgeS001G035082P00AtanShifted.lo = N3.frac (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_baaf61b74394d09a : q11EdgeS001G035082P00AtanShifted.hi = N3.frac (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanShifted_exact : atanS q11EdgeS001G035082P00AtanReduced = q11EdgeS001G035082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082P00AtanReduced q11EdgeS001G035082P00AtanRatio q11EdgeS001G035082P00AtanIndex q11EdgeS001G035082P00AtanSeries q11EdgeS001G035082P00AtanShifted
    q11EdgeS001G035082P00AtanIndex_exact q11EdgeS001G035082P00AtanRatio_exact q11EdgeS001G035082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P00AtanSeries.lo = N3.frac (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e3b7d4a78657319
  have hBridge5 : q11EdgeS001G035082P00AtanSeries.hi = N3.frac (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84b29528cf090d2c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082P00AtanSeries.lo) = N3.frac (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082P00AtanSeries.hi) = N3.frac (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082P00AtanShifted.lo = N3.frac (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ad165653a8096a3
  have hBridge17 : q11EdgeS001G035082P00AtanShifted.hi = N3.frac (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_baaf61b74394d09a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082P00AtanSeries.lo) = q11EdgeS001G035082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082P00AtanSeries.hi) = q11EdgeS001G035082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c8c646aa13898e5c : q11EdgeS001G035082P00AtanPositive.lo = N3.frac (4450837630491845415300579298124235086428168129531974173853750758524573215271147928031889219741791795885836814283925783076631556202282154236407297080577843122935017241106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06ea7fbd7b3e2a51 : q11EdgeS001G035082P00AtanPositive.hi = N3.frac (4450837630494527596482281870221047349379066691463841556246332344426505615779977284685712143778595077772533483597934828838152742174623843228823807670513943767467669004277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P00AtanPositive_exact : atanP q11EdgeS001G035082P00AtanMagnitude = q11EdgeS001G035082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082P00AtanMagnitude q11EdgeS001G035082P00AtanReduced q11EdgeS001G035082P00AtanShifted q11EdgeS001G035082P00AtanPositive
    q11EdgeS001G035082P00AtanReduced_exact q11EdgeS001G035082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P00AtanMagnitude = N3.frac (10775274997028198795079) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (1 : Int) * 663786144050000000000 < (10775274997028198795079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10111488852978198795078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082P00AtanShifted.lo = N3.frac (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ad165653a8096a3
  have hBridge24 : q11EdgeS001G035082P00AtanShifted.hi = N3.frac (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_baaf61b74394d09a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9512522361091075378722343613829984024407228193408870657493864641197517861855816711658902378155117086585575226246159967474904564480829808706241550884281815178253 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4450837630491845415300579298124235086428168129531974173853750758524573215271147928031889219741791795885836814283925783076631556202282154236407297080577843122935017241106936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P00AtanShifted.hi) = N3.frac (4450837630491845415300579298124235086428168129531974173853750758524573215271147928031889219741791795885836814283925783076631556202282154236407297080577843122935017241106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9512522360950451838756157828382091539135556973331935433189437472999672402473938153824483040154733723373984637649830560125643390240695002986340200340258072257523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4450837630494527596482281870221047349379066691463841556246332344426505615779977284685712143778595077772533483597934828838152742174623843228823807670513943767467669004277812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P00AtanShifted.lo) = N3.frac (4450837630494527596482281870221047349379066691463841556246332344426505615779977284685712143778595077772533483597934828838152742174623843228823807670513943767467669004277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082P00AtanPositive.lo = N3.frac (4450837630491845415300579298124235086428168129531974173853750758524573215271147928031889219741791795885836814283925783076631556202282154236407297080577843122935017241106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8c646aa13898e5c
  have hBridge46 : q11EdgeS001G035082P00AtanPositive.hi = N3.frac (4450837630494527596482281870221047349379066691463841556246332344426505615779977284685712143778595077772533483597934828838152742174623843228823807670513943767467669004277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06ea7fbd7b3e2a51
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4450837630491845415300579298124235086428168129531974173853750758524573215271147928031889219741791795885836814283925783076631556202282154236407297080577843122935017241106936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4450837630491845415300579298124235086428168129531974173853750758524573215271147928031889219741791795885836814283925783076631556202282154236407297080577843122935017241106936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P00AtanShifted.hi) = q11EdgeS001G035082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4450837630494527596482281870221047349379066691463841556246332344426505615779977284685712143778595077772533483597934828838152742174623843228823807670513943767467669004277812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4450837630494527596482281870221047349379066691463841556246332344426505615779977284685712143778595077772533483597934828838152742174623843228823807670513943767467669004277812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P00AtanShifted.lo) = q11EdgeS001G035082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082P00AtanValue_exact : atanI q11EdgeS001G035082P00AtanArgument = q11EdgeS001G035082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082P00AtanArgument q11EdgeS001G035082P00AtanMagnitude q11EdgeS001G035082P00AtanPositive q11EdgeS001G035082P00AtanValue
    q11EdgeS001G035082P00AtanMagnitude_exact q11EdgeS001G035082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P00AtanArgument = N3.frac (10775274997028198795079) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (0 : Int) * 663786144050000000000 ≤ (10775274997028198795079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10775274997028198795079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P00AtanPositive.lo = N3.frac (4450837630491845415300579298124235086428168129531974173853750758524573215271147928031889219741791795885836814283925783076631556202282154236407297080577843122935017241106936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8c646aa13898e5c
  have hBridge10 : q11EdgeS001G035082P00AtanPositive.hi = N3.frac (4450837630494527596482281870221047349379066691463841556246332344426505615779977284685712143778595077772533483597934828838152742174623843228823807670513943767467669004277812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06ea7fbd7b3e2a51
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1659461415059 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4450837630491845415300579298124235086428168129531974173853750758524573215271147928031889219741791795885836814283925783076631556202282154236407297080577843122935017241106936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1410983578600252841828546077702642377564635249997499272875141929768554915262038544630616964515258962675381242710480033640518577796327725720488840296250619840112748749737951232 rfl
  have hInt13 : (4450837630491845415300579298124235086428168129531974173853750758524573215271147928031889219741791795885836814283925783076631556202282154236407297080577843122935017241106936807 : Int) * 1099511627776 < ((1659461415059 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1538014020053381368866336520169341698667337569282697795970355263749252021918932761863721061661148092501852571020038834331685248625860424881254830209018218559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G035082P00AtanPositive.lo) = N3.frac (1659461415059) 1099511627776 := root129_rdn_cert (1659461415059 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1659461415061 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4450837630494527596482281870221047349379066691463841556246332344426505615779977284685712143778595077772533483597934828838152742174623843228823807670513943767467669004277812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1411075377030568904385712177651273292897715252544923185946911523628884572740766979105852337079683184501822614618593860027742529891158453637329233287240476345878453218101428223 rfl
  have hInt17 : (4450837630494527596482281870221047349379066691463841556246332344426505615779977284685712143778595077772533483597934828838152742174623843228823807670513943767467669004277812249 : Int) * 1099511627776 ≤ (1659461415061 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1537922221623065306309170420220710783334257566735273882898585669888922364440204327388485689096723870675411199111925007944461296531029696964414437218028362054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G035082P00AtanPositive.hi) = N3.frac (1659461415061) 1099511627776 := root129_rup_cert (1659461415061 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082P00AtanValue.lo = N3.frac (1659461415059) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G035082P00AtanValue.hi = N3.frac (1659461415061) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1659461415059 : Int) * 1099511627776 = (1659461415059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082P00AtanPositive.lo) = q11EdgeS001G035082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1659461415061 : Int) * 1099511627776 = (1659461415061 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082P00AtanPositive.hi) = q11EdgeS001G035082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082P00 : EV := ⟨⟨((-166100968037 : Rat) / 549755813888), ((-166100968035 : Rat) / 549755813888)⟩, ⟨((1685232279197 : Rat) / 2199023255552), ((1685232279199 : Rat) / 2199023255552)⟩, ⟨((1659461415059 : Rat) / 1099511627776), ((1659461415061 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G035082P00AtU_exact : edge q11EdgeS001G035082P00U q11EdgeS001G035082Y = q11EdgeS001G035082P00 := by
  refine q11Edge082_exact q11EdgeS001G035082P00U q11EdgeS001G035082Y q11EdgeS001G035082P00LogArgument q11EdgeS001G035082P00AtanArgument q11EdgeS001G035082P00LogValue q11EdgeS001G035082P00AtanValue q11EdgeS001G035082P00
    q11EdgeS001G035082P00LogArgument_exact q11EdgeS001G035082P00AtanArgument_exact q11EdgeS001G035082P00LogValue_exact q11EdgeS001G035082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P00U = N3.frac (10775274997028198795079) (5016804105376814605000) := rfl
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
  have hInt17 : 0 < (5016804105376814605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5016804105376814604999 rfl
  have hInt18 : (0 : Int) * 5016804105376814605000 ≤ (10775274997028198795079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10775274997028198795079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082P00LogValue.lo = N3.frac (1685232279197) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G035082P00LogValue.hi = N3.frac (1685232279199) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1685232279197 : Int) * (2199023255552 : Int) = (1685232279197 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.lo) = N3.frac (1685232279197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1685232279199 : Int) * (2199023255552 : Int) = (1685232279199 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.hi) = N3.frac (1685232279199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082P00AtanValue.lo = N3.frac (1659461415059) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G035082P00AtanValue.hi = N3.frac (1659461415061) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1685232279197 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-513790976355 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.lo) - (1 : Rat)) = N3.frac (-513790976355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2206413779254472344077328187392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10775274997028198795079 : Int) * (-513790976355 : Int) * (2206413779254472344077328187392000 : Int) = (-1107247812243347596478134795871409 : Int) * 5016804105376814605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1107247812243347596478134795871409) (2206413779254472344077328187392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (1659461415059 : Int) * (8618803825212782594052063232 : Int) = (1721136709221515958201484375 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082P00AtanValue.lo) = N3.frac (1721136709221515958201484375) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2206413779254472344077328187392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2206413779254472344077328187392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1107247812243347596478134795871409 : Int) * 8618803825212782594052063232 + (1721136709221515958201484375 : Int) * 2206413779254472344077328187392000) * (2206413779254472344077328187392000 : Int) = (-666636814682639511178554795871409 : Int) * 2206413779254472344077328187392000 * 8618803825212782594052063232 := rfl
  have hBridge57 : ((q11EdgeS001G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P00AtanValue.lo)) = N3.frac (-666636814682639511178554795871409) (2206413779254472344077328187392000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1685232279199 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-513790976353 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.hi) - (1 : Rat)) = N3.frac (-513790976353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10775274997028198795079 : Int) * (-513790976353 : Int) * (11032068896272361720386640936960000 : Int) = (-5536239061195187432396617581766887 : Int) * 5016804105376814605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5536239061195187432396617581766887) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (1659461415061 : Int) * (8618803825212782594052063232 : Int) = (1721136709223590289901640625 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082P00AtanValue.hi) = N3.frac (1721136709223590289901640625) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5536239061195187432396617581766887 : Int) * 8618803825212782594052063232 + (1721136709223590289901640625 : Int) * 11032068896272361720386640936960000) * (11032068896272361720386640936960000 : Int) = (-3333184073388991861322517581766887 : Int) * 11032068896272361720386640936960000 * 8618803825212782594052063232 := rfl
  have hBridge77 : ((q11EdgeS001G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P00AtanValue.hi)) = N3.frac (-3333184073388991861322517581766887) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2206413779254472344077328187392000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-332201936074 : Int) * 2206413779254472344077328187392000 ≤ (-666636814682639511178554795871409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1570343241631779228931162810351616 rfl
  have hInt80 : (-666636814682639511178554795871409 : Int) * 1099511627776 < ((-332201936074 : Int)+1) * 2206413779254472344077328187392000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636070537622693115146165377040383 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P00AtanValue.lo))) = N3.frac (-332201936074) 1099511627776 := root129_rdn_cert (-332201936074 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11032068896272361720386640936960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-332201936070 : Int)-1) * 11032068896272361720386640936960000 < (-3333184073388991861322517581766887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1369952157733107491528357537906687 rfl
  have hInt84 : (-3333184073388991861322517581766887 : Int) * 1099511627776 ≤ (-332201936070 : Int) * 11032068896272361720386640936960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9662116738539254228858283399053312 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P00AtanValue.hi))) = N3.frac (-332201936070) 1099511627776 := root129_rup_cert (-332201936070 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082P00.g.lo = N3.frac (-166100968037) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-332201936074 : Int) * 549755813888 = (-166100968037 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P00AtanValue.lo))) = q11EdgeS001G035082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082P00.g.hi = N3.frac (-166100968035) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-332201936070 : Int) * 549755813888 = (-166100968035 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P00AtanValue.hi))) = q11EdgeS001G035082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082P00.l.lo = N3.frac (1685232279197) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1685232279197 : Int) * 2199023255552 = (1685232279197 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.lo) = q11EdgeS001G035082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082P00.l.hi = N3.frac (1685232279199) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1685232279199 : Int) * 2199023255552 = (1685232279199 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P00LogValue.hi) = q11EdgeS001G035082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082P00.a.lo = N3.frac (1659461415059) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1659461415059 : Int) * 1099511627776 = (1659461415059 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G035082P00AtanValue.lo = q11EdgeS001G035082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082P00.a.hi = N3.frac (1659461415061) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1659461415061 : Int) * 1099511627776 = (1659461415061 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G035082P00AtanValue.hi = q11EdgeS001G035082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082P00_exact : edge (q11EdgeS001G035082X - pinnedEdge 0) q11EdgeS001G035082Y = q11EdgeS001G035082P00 := by
  rw [q11EdgeS001G035082P00U_exact]
  exact q11EdgeS001G035082P00AtU_exact

end Li2Lean.P0.Q11Data
end
