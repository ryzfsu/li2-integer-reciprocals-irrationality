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
def q11EdgeS003G002082P08U : Rat := ((5719831084262549492159 : Rat) / 5044400025523104205000)
def q11EdgeS003G002082P08LogArgument : Rat := ((33880658501724646355950357176544948802481281 : Rat) / 25445971617497494354832848259288682025000000)
def q11EdgeS003G002082P08AtanArgument : Rat := ((5719831084262549492159 : Rat) / 1078976769550000000000)
theorem q11EdgeS003G002082P08U_exact : q11EdgeS003G002082X - pinnedEdge 8 = q11EdgeS003G002082P08U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 32 - (40 : Int) * 5044400025523104205000) * (5044400025523104205000 : Int) = (5719831084262549492159 : Int) * 5044400025523104205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G002082X - pinnedEdge 8) = N3.frac (5719831084262549492159) (5044400025523104205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082P08U = N3.frac (5719831084262549492159) (5044400025523104205000) := rfl
  have hInt9 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5719831084262549492159 : Int) * 5044400025523104205000 = (5719831084262549492159 : Int) * 5044400025523104205000 := rfl
  have hBridge12 : (q11EdgeS003G002082X - pinnedEdge 8) = q11EdgeS003G002082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082P08LogArgument_exact : q11EdgeS003G002082P08U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082P08LogArgument := by
  have hBridge1 : q11EdgeS003G002082P08U = N3.frac (5719831084262549492159) (5044400025523104205000) := rfl
  have hInt2 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5719831084262549492159 : Int) * (5719831084262549492159 : Int) * (25445971617497494354832848259288682025000000 : Int) = (32716467632496092548747857176544948802481281 : Int) * 5044400025523104205000 * 5044400025523104205000 := rfl
  have hBridge6 : (q11EdgeS003G002082P08U * q11EdgeS003G002082P08U) = N3.frac (32716467632496092548747857176544948802481281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08U ^ 2) = (q11EdgeS003G002082P08U * q11EdgeS003G002082P08U) := pow_two q11EdgeS003G002082P08U
  have hBridge8 : (q11EdgeS003G002082P08U ^ 2) = N3.frac (32716467632496092548747857176544948802481281) (25445971617497494354832848259288682025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32716467632496092548747857176544948802481281 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 25445971617497494354832848259288682025000000) * (25445971617497494354832848259288682025000000 : Int) = (33880658501724646355950357176544948802481281 : Int) * 25445971617497494354832848259288682025000000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082P08U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (33880658501724646355950357176544948802481281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082P08LogArgument = N3.frac (33880658501724646355950357176544948802481281) (25445971617497494354832848259288682025000000) := rfl
  have hInt23 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33880658501724646355950357176544948802481281 : Int) * 25445971617497494354832848259288682025000000 = (33880658501724646355950357176544948802481281 : Int) * 25445971617497494354832848259288682025000000 := rfl
  have hBridge26 : ((q11EdgeS003G002082P08U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082P08AtanArgument_exact : q11EdgeS003G002082P08U / q11EdgeS003G002082Y = q11EdgeS003G002082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G002082P08U = N3.frac (5719831084262549492159) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5719831084262549492159 : Int) * 1008880005104620841 * (1078976769550000000000 : Int) = (5719831084262549492159 : Int) * 5044400025523104205000 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082P08U / q11EdgeS003G002082Y) = N3.frac (5719831084262549492159) (1078976769550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082P08AtanArgument = N3.frac (5719831084262549492159) (1078976769550000000000) := rfl
  have hInt10 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5719831084262549492159 : Int) * 1078976769550000000000 = (5719831084262549492159 : Int) * 1078976769550000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082P08U / q11EdgeS003G002082Y) = q11EdgeS003G002082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082P08LogK : Int := 0
def q11EdgeS003G002082P08LogDown : Rat := ((1463971529141 : Rat) / 1099511627776)
def q11EdgeS003G002082P08LogUp : Rat := ((731985764571 : Rat) / 549755813888)
def q11EdgeS003G002082P08LogY : Rat := ((364459901365 : Rat) / 2563483156917)
theorem q11EdgeS003G002082P08LogK_exact : logRed q11EdgeS003G002082P08LogArgument = q11EdgeS003G002082P08LogK := by
  have hBridge1 : q11EdgeS003G002082P08LogArgument = N3.frac (33880658501724646355950357176544948802481281) (25445971617497494354832848259288682025000000) := rfl
  have hInt2 : (25445971617497494354832848259288682025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10220642274738086359476354861111591046565121 : Int) * 33880658501724646355950357176544948802481281 + (-13608523022189344091901561666085004608980038 : Int) * 25445971617497494354832848259288682025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082P08LogArgument.num = (33880658501724646355950357176544948802481281 : Int) ∧ q11EdgeS003G002082P08LogArgument.den = (25445971617497494354832848259288682025000000 : Nat) := N3.canonical hInt2 (10220642274738086359476354861111591046565121) (-13608523022189344091901561666085004608980038) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33880658501724646355950357176544948802481281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33880658501724646355950357176544948802481281 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33880658501724646355950357176544948802481281 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25445971617497494354832848259288682025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25445971617497494354832848259288682025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25445971617497494354832848259288682025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33880658501724646355950357176544948802481281 : Int) * 1 * (25445971617497494354832848259288682025000000 : Int) = (33880658501724646355950357176544948802481281 : Int) * 25445971617497494354832848259288682025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082P08LogArgument / pow2z (0 : Int)) = N3.frac (33880658501724646355950357176544948802481281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33880658501724646355950357176544948802481281 : Int) * 3 ≤ (4 : Int) * 25445971617497494354832848259288682025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141910964816038351480321507519881692556157 rfl
  have hBridge42 : (q11EdgeS003G002082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt45 : (2 : Int) * 25445971617497494354832848259288682025000000 ≤ (33880658501724646355950357176544948802481281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50750032270178950358185375011057482357443843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G002082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G002082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33880658501724646355950357176544948802481281 : Int) - (Nat.log2 25445971617497494354832848259288682025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G002082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G002082P08LogDown_exact : rdn (q11EdgeS003G002082P08LogArgument / pow2z q11EdgeS003G002082P08LogK) = q11EdgeS003G002082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G002082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P08LogArgument = N3.frac (33880658501724646355950357176544948802481281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33880658501724646355950357176544948802481281 : Int) * 1 * (25445971617497494354832848259288682025000000 : Int) = (33880658501724646355950357176544948802481281 : Int) * 25445971617497494354832848259288682025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P08LogArgument / pow2z q11EdgeS003G002082P08LogK) = N3.frac (33880658501724646355950357176544948802481281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25445971617497494354832848259288682025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1463971529141 : Int) * 25445971617497494354832848259288682025000000 ≤ (33880658501724646355950357176544948802481281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7747255788263813024268184353004789554661056 rfl
  have hInt18 : (33880658501724646355950357176544948802481281 : Int) * 1099511627776 < ((1463971529141 : Int)+1) * 25445971617497494354832848259288682025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17698715829233681330564663906283892470338943 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082P08LogArgument / pow2z q11EdgeS003G002082P08LogK)) = N3.frac (1463971529141) 1099511627776 := root129_rdn_cert (1463971529141 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P08LogDown = N3.frac (1463971529141) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463971529141 : Int) * 1099511627776 = (1463971529141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082P08LogArgument / pow2z q11EdgeS003G002082P08LogK)) = q11EdgeS003G002082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P08LogUp_exact : rup (q11EdgeS003G002082P08LogArgument / pow2z q11EdgeS003G002082P08LogK) = q11EdgeS003G002082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G002082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P08LogArgument = N3.frac (33880658501724646355950357176544948802481281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33880658501724646355950357176544948802481281 : Int) * 1 * (25445971617497494354832848259288682025000000 : Int) = (33880658501724646355950357176544948802481281 : Int) * 25445971617497494354832848259288682025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P08LogArgument / pow2z q11EdgeS003G002082P08LogK) = N3.frac (33880658501724646355950357176544948802481281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25445971617497494354832848259288682025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1463971529142 : Int)-1) * 25445971617497494354832848259288682025000000 < (33880658501724646355950357176544948802481281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7747255788263813024268184353004789554661055 rfl
  have hInt18 : (33880658501724646355950357176544948802481281 : Int) * 1099511627776 ≤ (1463971529142 : Int) * 25445971617497494354832848259288682025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17698715829233681330564663906283892470338944 rfl
  have hBridge19 : (rup (q11EdgeS003G002082P08LogArgument / pow2z q11EdgeS003G002082P08LogK)) = N3.frac (1463971529142) 1099511627776 := root129_rup_cert (1463971529142 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P08LogUp = N3.frac (731985764571) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463971529142 : Int) * 549755813888 = (731985764571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082P08LogArgument / pow2z q11EdgeS003G002082P08LogK)) = q11EdgeS003G002082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P08LogY_exact : logCoordinate q11EdgeS003G002082P08LogDown = q11EdgeS003G002082P08LogY := by
  have hBridge1 : q11EdgeS003G002082P08LogDown = N3.frac (1463971529141) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1463971529141 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (364459901365 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082P08LogDown - (1 : Rat)) = N3.frac (364459901365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1463971529141 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2563483156917 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082P08LogDown + (1 : Rat)) = N3.frac (2563483156917) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (364459901365 : Int) * 1099511627776 * (2563483156917 : Int) = (364459901365 : Int) * 1099511627776 * (2563483156917 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082P08LogDown - (1 : Rat)) / (q11EdgeS003G002082P08LogDown + (1 : Rat))) = N3.frac (364459901365) (2563483156917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082P08LogDown = ((q11EdgeS003G002082P08LogDown - (1 : Rat)) / (q11EdgeS003G002082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082P08LogDown = N3.frac (364459901365) (2563483156917) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt23 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (364459901365 : Int) * 2563483156917 = (364459901365 : Int) * 2563483156917 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082P08LogDown = q11EdgeS003G002082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082P08LogH0 : Rat := ((45240588990232668371035061782726567037901246909851031946639003290144215999313786009965473509658835682498939654444575719808588 : Rat) / 44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313)
def q11EdgeS003G002082P08LogH1 : Rat := ((2307308678247985088745632524581218550253501542674206007828556768916075452073359327610756410571072499 : Rat) / 6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817)
def q11EdgeS003G002082P08LogH2 : Rat := ((1055792498675661038277207779532515392351402159345739178246917605212856757728 : Rat) / 5202645617611212532811012907005096694526603408238019394667154383866553901765)
def q11EdgeS003G002082P08LogH3 : Rat := ((160871498709918116350487923689061082529870661644077 : Rat) / 1108386796475655793971564286618543694713521678706239)
def q11EdgeS003G002082P08LogH4 : Rat := ((2721532741892426024228252 : Rat) / 24095301617922877631464593)
def q11EdgeS003G002082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P08LogP1 : Rat := ((132831019702985528863225 : Rat) / 6571445895797148444944889)
def q11EdgeS003G002082P08LogP2 : Rat := ((17644079795334929776500830543658149560757400625 : Rat) / 43183901161389186778112894283839364729098247222321)
def q11EdgeS003G002082P08LogP3 : Rat := ((2343681110935182934734515902564789102301788703331302387857962154515625 : Rat) / 283780670051520683607873431291187092428723822267528330618208420938175667369)
def q11EdgeS003G002082P08LogP4 : Rat := ((311313551824146297429716517947342140403949150267944610566558861736899738126748605706750390625 : Rat) / 1864849319516630354639541996054179907333993362190398496441405724205371515728972590348711792000627041)
def q11EdgeS003G002082P08LogP5 : Rat := ((41352096536159583364052814781350241709798469227889951493575569701925749133720401365786245515853098553931480947265625 : Rat) / 12254756407017665663337628782643175171833696923860337403291362001543820339114113314958520036321372610325202124189154688143449)
def q11EdgeS003G002082P08LogP6 : Rat := ((5492841149754373257937862693090055370597028213102127540452968352863237372621294702015212482509906143306599713198227841174843187578369140625 : Rat) / 80531468694890048228855060053446674454411517291225733056735604801042301876918901611566115211823396528441230812912719430600722433443676803268531382161)
theorem q11EdgeS003G002082P08LogH6_exact : hsum (q11EdgeS003G002082P08LogY ^ 2) 6 0 = q11EdgeS003G002082P08LogH6 := by
  have hBridge1 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt2 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge6 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge8 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082P08LogH5_exact : hsum (q11EdgeS003G002082P08LogY ^ 2) 5 1 = q11EdgeS003G002082P08LogH5 := by
  have hBridge1 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt2 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge6 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge8 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132831019702985528863225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6571445895797148444944889 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH6)) = q11EdgeS003G002082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P08LogY ^ 2) 5 0 q11EdgeS003G002082P08LogH6 q11EdgeS003G002082P08LogH5 q11EdgeS003G002082P08LogH6_exact hBridge32
theorem q11EdgeS003G002082P08LogH4_exact : hsum (q11EdgeS003G002082P08LogY ^ 2) 4 2 = q11EdgeS003G002082P08LogH4 := by
  have hBridge1 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt2 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge6 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge8 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P08LogH4 = N3.frac (2721532741892426024228252) (24095301617922877631464593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72285904853768632894393779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132831019702985528863225 : Int) * (1 : Int) * (72285904853768632894393779 : Int) = (132831019702985528863225 : Int) * 6571445895797148444944889 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH5) = N3.frac (132831019702985528863225) (72285904853768632894393779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72285904853768632894393779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24095301617922877631464593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72285904853768632894393779 + (132831019702985528863225 : Int) * 9) * (24095301617922877631464593 : Int) = (2721532741892426024228252 : Int) * 9 * 72285904853768632894393779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH5)) = N3.frac (2721532741892426024228252) (24095301617922877631464593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24095301617922877631464593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24095301617922877631464593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2721532741892426024228252 : Int) * 24095301617922877631464593 = (2721532741892426024228252 : Int) * 24095301617922877631464593 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH5)) = q11EdgeS003G002082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P08LogY ^ 2) 4 1 q11EdgeS003G002082P08LogH5 q11EdgeS003G002082P08LogH4 q11EdgeS003G002082P08LogH5_exact hBridge32
theorem q11EdgeS003G002082P08LogH3_exact : hsum (q11EdgeS003G002082P08LogY ^ 2) 3 3 = q11EdgeS003G002082P08LogH3 := by
  have hBridge1 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt2 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge6 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge8 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P08LogH3 = N3.frac (160871498709918116350487923689061082529870661644077) (1108386796475655793971564286618543694713521678706239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P08LogH4 = N3.frac (2721532741892426024228252) (24095301617922877631464593) := rfl
  have hInt19 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24095301617922877631464593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158340970925093684853080612374077670673360239815177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132831019702985528863225 : Int) * (2721532741892426024228252 : Int) * (158340970925093684853080612374077670673360239815177 : Int) = (361503969260633071058187330711915979501488832700 : Int) * 6571445895797148444944889 * 24095301617922877631464593 := rfl
  have hBridge23 : ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH4) = N3.frac (361503969260633071058187330711915979501488832700) (158340970925093684853080612374077670673360239815177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158340970925093684853080612374077670673360239815177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1108386796475655793971564286618543694713521678706239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158340970925093684853080612374077670673360239815177 + (361503969260633071058187330711915979501488832700 : Int) * 7) * (1108386796475655793971564286618543694713521678706239 : Int) = (160871498709918116350487923689061082529870661644077 : Int) * 7 * 158340970925093684853080612374077670673360239815177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH4)) = N3.frac (160871498709918116350487923689061082529870661644077) (1108386796475655793971564286618543694713521678706239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1108386796475655793971564286618543694713521678706239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1108386796475655793971564286618543694713521678706239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160871498709918116350487923689061082529870661644077 : Int) * 1108386796475655793971564286618543694713521678706239 = (160871498709918116350487923689061082529870661644077 : Int) * 1108386796475655793971564286618543694713521678706239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH4)) = q11EdgeS003G002082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P08LogY ^ 2) 3 2 q11EdgeS003G002082P08LogH4 q11EdgeS003G002082P08LogH3 q11EdgeS003G002082P08LogH4_exact hBridge32
theorem q11EdgeS003G002082P08LogH2_exact : hsum (q11EdgeS003G002082P08LogY ^ 2) 2 4 = q11EdgeS003G002082P08LogH2 := by
  have hBridge1 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt2 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge6 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge8 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P08LogH2 = N3.frac (1055792498675661038277207779532515392351402159345739178246917605212856757728) (5202645617611212532811012907005096694526603408238019394667154383866553901765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P08LogH3 = N3.frac (160871498709918116350487923689061082529870661644077) (1108386796475655793971564286618543694713521678706239) := rfl
  have hInt19 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1108386796475655793971564286618543694713521678706239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1040529123522242506562202581401019338905320681647603878933430876773310780353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132831019702985528863225 : Int) * (160871498709918116350487923689061082529870661644077 : Int) * (1040529123522242506562202581401019338905320681647603878933430876773310780353 : Int) = (3052675030683706343001039626299210689216295539627059862697345687909195475 : Int) * 6571445895797148444944889 * 1108386796475655793971564286618543694713521678706239 := rfl
  have hBridge23 : ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH3) = N3.frac (3052675030683706343001039626299210689216295539627059862697345687909195475) (1040529123522242506562202581401019338905320681647603878933430876773310780353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1040529123522242506562202581401019338905320681647603878933430876773310780353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5202645617611212532811012907005096694526603408238019394667154383866553901765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1040529123522242506562202581401019338905320681647603878933430876773310780353 + (3052675030683706343001039626299210689216295539627059862697345687909195475 : Int) * 5) * (5202645617611212532811012907005096694526603408238019394667154383866553901765 : Int) = (1055792498675661038277207779532515392351402159345739178246917605212856757728 : Int) * 5 * 1040529123522242506562202581401019338905320681647603878933430876773310780353 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH3)) = N3.frac (1055792498675661038277207779532515392351402159345739178246917605212856757728) (5202645617611212532811012907005096694526603408238019394667154383866553901765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5202645617611212532811012907005096694526603408238019394667154383866553901765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5202645617611212532811012907005096694526603408238019394667154383866553901765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1055792498675661038277207779532515392351402159345739178246917605212856757728 : Int) * 5202645617611212532811012907005096694526603408238019394667154383866553901765 = (1055792498675661038277207779532515392351402159345739178246917605212856757728 : Int) * 5202645617611212532811012907005096694526603408238019394667154383866553901765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH3)) = q11EdgeS003G002082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P08LogY ^ 2) 2 3 q11EdgeS003G002082P08LogH3 q11EdgeS003G002082P08LogH2 q11EdgeS003G002082P08LogH3_exact hBridge32
theorem q11EdgeS003G002082P08LogH1_exact : hsum (q11EdgeS003G002082P08LogY ^ 2) 1 5 = q11EdgeS003G002082P08LogH1 := by
  have hBridge1 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt2 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge6 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge8 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P08LogH1 = N3.frac (2307308678247985088745632524581218550253501542674206007828556768916075452073359327610756410571072499) (6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P08LogH2 = N3.frac (1055792498675661038277207779532515392351402159345739178246917605212856757728) (5202645617611212532811012907005096694526603408238019394667154383866553901765) := rfl
  have hInt19 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5202645617611212532811012907005096694526603408238019394667154383866553901765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132831019702985528863225 : Int) * (1055792498675661038277207779532515392351402159345739178246917605212856757728 : Int) * (6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 : Int) = (28048398838770210852858973848331996845287433330385623289060883776176932849059494962330887014750560 : Int) * 6571445895797148444944889 * 5202645617611212532811012907005096694526603408238019394667154383866553901765 := rfl
  have hBridge23 : ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH2) = N3.frac (28048398838770210852858973848331996845287433330385623289060883776176932849059494962330887014750560) (6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 + (28048398838770210852858973848331996845287433330385623289060883776176932849059494962330887014750560 : Int) * 3) * (6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 : Int) = (2307308678247985088745632524581218550253501542674206007828556768916075452073359327610756410571072499 : Int) * 3 * 6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH2)) = N3.frac (2307308678247985088745632524581218550253501542674206007828556768916075452073359327610756410571072499) (6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2307308678247985088745632524581218550253501542674206007828556768916075452073359327610756410571072499 : Int) * 6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 = (2307308678247985088745632524581218550253501542674206007828556768916075452073359327610756410571072499 : Int) * 6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH2)) = q11EdgeS003G002082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P08LogY ^ 2) 1 4 q11EdgeS003G002082P08LogH2 q11EdgeS003G002082P08LogH1 q11EdgeS003G002082P08LogH2_exact hBridge32
theorem q11EdgeS003G002082P08LogH0_exact : hsum (q11EdgeS003G002082P08LogY ^ 2) 0 6 = q11EdgeS003G002082P08LogH0 := by
  have hBridge1 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt2 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge6 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge8 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P08LogH0 = N3.frac (45240588990232668371035061782726567037901246909851031946639003290144215999313786009965473509658835682498939654444575719808588) (44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P08LogH1 = N3.frac (2307308678247985088745632524581218550253501542674206007828556768916075452073359327610756410571072499) (6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817) := rfl
  have hInt19 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132831019702985528863225 : Int) * (2307308678247985088745632524581218550253501542674206007828556768916075452073359327610756410571072499 : Int) * (44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 : Int) = (306482164501227605463756246368258074511024855696461467904009284483541422562037188450900043147136111306531865751008529949275 : Int) * 6571445895797148444944889 * 6837780838227644633678320652198659660224642328031461153618487655419695557672899497945276570668965817 := rfl
  have hBridge23 : ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH1) = N3.frac (306482164501227605463756246368258074511024855696461467904009284483541422562037188450900043147136111306531865751008529949275) (44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 + (306482164501227605463756246368258074511024855696461467904009284483541422562037188450900043147136111306531865751008529949275 : Int) * 1) * (44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 : Int) = (45240588990232668371035061782726567037901246909851031946639003290144215999313786009965473509658835682498939654444575719808588 : Int) * 1 * 44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH1)) = N3.frac (45240588990232668371035061782726567037901246909851031946639003290144215999313786009965473509658835682498939654444575719808588) (44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45240588990232668371035061782726567037901246909851031946639003290144215999313786009965473509658835682498939654444575719808588 : Int) * 44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 = (45240588990232668371035061782726567037901246909851031946639003290144215999313786009965473509658835682498939654444575719808588 : Int) * 44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P08LogY ^ 2) * q11EdgeS003G002082P08LogH1)) = q11EdgeS003G002082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P08LogY ^ 2) 0 5 q11EdgeS003G002082P08LogH1 q11EdgeS003G002082P08LogH0 q11EdgeS003G002082P08LogH1_exact hBridge32
theorem q11EdgeS003G002082P08LogP0_exact : (q11EdgeS003G002082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P08LogP0 := by
  have hBridge1 : q11EdgeS003G002082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082P08LogP1_exact : (q11EdgeS003G002082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P08LogP1 := by
  have hBridge1 : q11EdgeS003G002082P08LogP1 = N3.frac (132831019702985528863225) (6571445895797148444944889) := rfl
  have hBridge2 : q11EdgeS003G002082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt4 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge8 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge10 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132831019702985528863225 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 1 * 6571445895797148444944889 := rfl
  have hBridge15 : (q11EdgeS003G002082P08LogP0 * (q11EdgeS003G002082P08LogY ^ 2)) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132831019702985528863225 : Int) * 6571445895797148444944889 = (132831019702985528863225 : Int) * 6571445895797148444944889 := rfl
  have hBridge19 : (q11EdgeS003G002082P08LogP0 * (q11EdgeS003G002082P08LogY ^ 2)) = q11EdgeS003G002082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P08LogY ^ 2) 0 q11EdgeS003G002082P08LogP0 q11EdgeS003G002082P08LogP1 q11EdgeS003G002082P08LogP0_exact hBridge19
theorem q11EdgeS003G002082P08LogP2_exact : (q11EdgeS003G002082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P08LogP2 := by
  have hBridge1 : q11EdgeS003G002082P08LogP2 = N3.frac (17644079795334929776500830543658149560757400625) (43183901161389186778112894283839364729098247222321) := rfl
  have hBridge2 : q11EdgeS003G002082P08LogP1 = N3.frac (132831019702985528863225) (6571445895797148444944889) := rfl
  have hBridge3 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt4 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge8 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge10 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge9.trans hBridge8
  have hInt11 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43183901161389186778112894283839364729098247222321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132831019702985528863225 : Int) * (132831019702985528863225 : Int) * (43183901161389186778112894283839364729098247222321 : Int) = (17644079795334929776500830543658149560757400625 : Int) * 6571445895797148444944889 * 6571445895797148444944889 := rfl
  have hBridge15 : (q11EdgeS003G002082P08LogP1 * (q11EdgeS003G002082P08LogY ^ 2)) = N3.frac (17644079795334929776500830543658149560757400625) (43183901161389186778112894283839364729098247222321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43183901161389186778112894283839364729098247222321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43183901161389186778112894283839364729098247222321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17644079795334929776500830543658149560757400625 : Int) * 43183901161389186778112894283839364729098247222321 = (17644079795334929776500830543658149560757400625 : Int) * 43183901161389186778112894283839364729098247222321 := rfl
  have hBridge19 : (q11EdgeS003G002082P08LogP1 * (q11EdgeS003G002082P08LogY ^ 2)) = q11EdgeS003G002082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P08LogY ^ 2) 1 q11EdgeS003G002082P08LogP1 q11EdgeS003G002082P08LogP2 q11EdgeS003G002082P08LogP1_exact hBridge19
theorem q11EdgeS003G002082P08LogP3_exact : (q11EdgeS003G002082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P08LogP3 := by
  have hBridge1 : q11EdgeS003G002082P08LogP3 = N3.frac (2343681110935182934734515902564789102301788703331302387857962154515625) (283780670051520683607873431291187092428723822267528330618208420938175667369) := rfl
  have hBridge2 : q11EdgeS003G002082P08LogP2 = N3.frac (17644079795334929776500830543658149560757400625) (43183901161389186778112894283839364729098247222321) := rfl
  have hBridge3 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt4 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge8 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge10 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge9.trans hBridge8
  have hInt11 : (43183901161389186778112894283839364729098247222321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (283780670051520683607873431291187092428723822267528330618208420938175667369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17644079795334929776500830543658149560757400625 : Int) * (132831019702985528863225 : Int) * (283780670051520683607873431291187092428723822267528330618208420938175667369 : Int) = (2343681110935182934734515902564789102301788703331302387857962154515625 : Int) * 43183901161389186778112894283839364729098247222321 * 6571445895797148444944889 := rfl
  have hBridge15 : (q11EdgeS003G002082P08LogP2 * (q11EdgeS003G002082P08LogY ^ 2)) = N3.frac (2343681110935182934734515902564789102301788703331302387857962154515625) (283780670051520683607873431291187092428723822267528330618208420938175667369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (283780670051520683607873431291187092428723822267528330618208420938175667369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (283780670051520683607873431291187092428723822267528330618208420938175667369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2343681110935182934734515902564789102301788703331302387857962154515625 : Int) * 283780670051520683607873431291187092428723822267528330618208420938175667369 = (2343681110935182934734515902564789102301788703331302387857962154515625 : Int) * 283780670051520683607873431291187092428723822267528330618208420938175667369 := rfl
  have hBridge19 : (q11EdgeS003G002082P08LogP2 * (q11EdgeS003G002082P08LogY ^ 2)) = q11EdgeS003G002082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P08LogY ^ 2) 2 q11EdgeS003G002082P08LogP2 q11EdgeS003G002082P08LogP3 q11EdgeS003G002082P08LogP2_exact hBridge19
theorem q11EdgeS003G002082P08LogP4_exact : (q11EdgeS003G002082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P08LogP4 := by
  have hBridge1 : q11EdgeS003G002082P08LogP4 = N3.frac (311313551824146297429716517947342140403949150267944610566558861736899738126748605706750390625) (1864849319516630354639541996054179907333993362190398496441405724205371515728972590348711792000627041) := rfl
  have hBridge2 : q11EdgeS003G002082P08LogP3 = N3.frac (2343681110935182934734515902564789102301788703331302387857962154515625) (283780670051520683607873431291187092428723822267528330618208420938175667369) := rfl
  have hBridge3 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt4 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge8 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge10 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge9.trans hBridge8
  have hInt11 : (283780670051520683607873431291187092428723822267528330618208420938175667369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1864849319516630354639541996054179907333993362190398496441405724205371515728972590348711792000627041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2343681110935182934734515902564789102301788703331302387857962154515625 : Int) * (132831019702985528863225 : Int) * (1864849319516630354639541996054179907333993362190398496441405724205371515728972590348711792000627041 : Int) = (311313551824146297429716517947342140403949150267944610566558861736899738126748605706750390625 : Int) * 283780670051520683607873431291187092428723822267528330618208420938175667369 * 6571445895797148444944889 := rfl
  have hBridge15 : (q11EdgeS003G002082P08LogP3 * (q11EdgeS003G002082P08LogY ^ 2)) = N3.frac (311313551824146297429716517947342140403949150267944610566558861736899738126748605706750390625) (1864849319516630354639541996054179907333993362190398496441405724205371515728972590348711792000627041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1864849319516630354639541996054179907333993362190398496441405724205371515728972590348711792000627041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1864849319516630354639541996054179907333993362190398496441405724205371515728972590348711792000627041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (311313551824146297429716517947342140403949150267944610566558861736899738126748605706750390625 : Int) * 1864849319516630354639541996054179907333993362190398496441405724205371515728972590348711792000627041 = (311313551824146297429716517947342140403949150267944610566558861736899738126748605706750390625 : Int) * 1864849319516630354639541996054179907333993362190398496441405724205371515728972590348711792000627041 := rfl
  have hBridge19 : (q11EdgeS003G002082P08LogP3 * (q11EdgeS003G002082P08LogY ^ 2)) = q11EdgeS003G002082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P08LogY ^ 2) 3 q11EdgeS003G002082P08LogP3 q11EdgeS003G002082P08LogP4 q11EdgeS003G002082P08LogP3_exact hBridge19
theorem q11EdgeS003G002082P08LogP5_exact : (q11EdgeS003G002082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P08LogP5 := by
  have hBridge1 : q11EdgeS003G002082P08LogP5 = N3.frac (41352096536159583364052814781350241709798469227889951493575569701925749133720401365786245515853098553931480947265625) (12254756407017665663337628782643175171833696923860337403291362001543820339114113314958520036321372610325202124189154688143449) := rfl
  have hBridge2 : q11EdgeS003G002082P08LogP4 = N3.frac (311313551824146297429716517947342140403949150267944610566558861736899738126748605706750390625) (1864849319516630354639541996054179907333993362190398496441405724205371515728972590348711792000627041) := rfl
  have hBridge3 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt4 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge8 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge10 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge9.trans hBridge8
  have hInt11 : (1864849319516630354639541996054179907333993362190398496441405724205371515728972590348711792000627041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12254756407017665663337628782643175171833696923860337403291362001543820339114113314958520036321372610325202124189154688143449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311313551824146297429716517947342140403949150267944610566558861736899738126748605706750390625 : Int) * (132831019702985528863225 : Int) * (12254756407017665663337628782643175171833696923860337403291362001543820339114113314958520036321372610325202124189154688143449 : Int) = (41352096536159583364052814781350241709798469227889951493575569701925749133720401365786245515853098553931480947265625 : Int) * 1864849319516630354639541996054179907333993362190398496441405724205371515728972590348711792000627041 * 6571445895797148444944889 := rfl
  have hBridge15 : (q11EdgeS003G002082P08LogP4 * (q11EdgeS003G002082P08LogY ^ 2)) = N3.frac (41352096536159583364052814781350241709798469227889951493575569701925749133720401365786245515853098553931480947265625) (12254756407017665663337628782643175171833696923860337403291362001543820339114113314958520036321372610325202124189154688143449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12254756407017665663337628782643175171833696923860337403291362001543820339114113314958520036321372610325202124189154688143449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12254756407017665663337628782643175171833696923860337403291362001543820339114113314958520036321372610325202124189154688143449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41352096536159583364052814781350241709798469227889951493575569701925749133720401365786245515853098553931480947265625 : Int) * 12254756407017665663337628782643175171833696923860337403291362001543820339114113314958520036321372610325202124189154688143449 = (41352096536159583364052814781350241709798469227889951493575569701925749133720401365786245515853098553931480947265625 : Int) * 12254756407017665663337628782643175171833696923860337403291362001543820339114113314958520036321372610325202124189154688143449 := rfl
  have hBridge19 : (q11EdgeS003G002082P08LogP4 * (q11EdgeS003G002082P08LogY ^ 2)) = q11EdgeS003G002082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P08LogY ^ 2) 4 q11EdgeS003G002082P08LogP4 q11EdgeS003G002082P08LogP5 q11EdgeS003G002082P08LogP4_exact hBridge19
theorem q11EdgeS003G002082P08LogP6_exact : (q11EdgeS003G002082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P08LogP6 := by
  have hBridge1 : q11EdgeS003G002082P08LogP6 = N3.frac (5492841149754373257937862693090055370597028213102127540452968352863237372621294702015212482509906143306599713198227841174843187578369140625) (80531468694890048228855060053446674454411517291225733056735604801042301876918901611566115211823396528441230812912719430600722433443676803268531382161) := rfl
  have hBridge2 : q11EdgeS003G002082P08LogP5 = N3.frac (41352096536159583364052814781350241709798469227889951493575569701925749133720401365786245515853098553931480947265625) (12254756407017665663337628782643175171833696923860337403291362001543820339114113314958520036321372610325202124189154688143449) := rfl
  have hBridge3 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hInt4 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge8 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge10 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge9.trans hBridge8
  have hInt11 : (12254756407017665663337628782643175171833696923860337403291362001543820339114113314958520036321372610325202124189154688143449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80531468694890048228855060053446674454411517291225733056735604801042301876918901611566115211823396528441230812912719430600722433443676803268531382161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41352096536159583364052814781350241709798469227889951493575569701925749133720401365786245515853098553931480947265625 : Int) * (132831019702985528863225 : Int) * (80531468694890048228855060053446674454411517291225733056735604801042301876918901611566115211823396528441230812912719430600722433443676803268531382161 : Int) = (5492841149754373257937862693090055370597028213102127540452968352863237372621294702015212482509906143306599713198227841174843187578369140625 : Int) * 12254756407017665663337628782643175171833696923860337403291362001543820339114113314958520036321372610325202124189154688143449 * 6571445895797148444944889 := rfl
  have hBridge15 : (q11EdgeS003G002082P08LogP5 * (q11EdgeS003G002082P08LogY ^ 2)) = N3.frac (5492841149754373257937862693090055370597028213102127540452968352863237372621294702015212482509906143306599713198227841174843187578369140625) (80531468694890048228855060053446674454411517291225733056735604801042301876918901611566115211823396528441230812912719430600722433443676803268531382161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80531468694890048228855060053446674454411517291225733056735604801042301876918901611566115211823396528441230812912719430600722433443676803268531382161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80531468694890048228855060053446674454411517291225733056735604801042301876918901611566115211823396528441230812912719430600722433443676803268531382161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5492841149754373257937862693090055370597028213102127540452968352863237372621294702015212482509906143306599713198227841174843187578369140625 : Int) * 80531468694890048228855060053446674454411517291225733056735604801042301876918901611566115211823396528441230812912719430600722433443676803268531382161 = (5492841149754373257937862693090055370597028213102127540452968352863237372621294702015212482509906143306599713198227841174843187578369140625 : Int) * 80531468694890048228855060053446674454411517291225733056735604801042301876918901611566115211823396528441230812912719430600722433443676803268531382161 := rfl
  have hBridge19 : (q11EdgeS003G002082P08LogP5 * (q11EdgeS003G002082P08LogY ^ 2)) = q11EdgeS003G002082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P08LogY ^ 2) 5 q11EdgeS003G002082P08LogP5 q11EdgeS003G002082P08LogP6 q11EdgeS003G002082P08LogP5_exact hBridge19
def q11EdgeS003G002082P08LogPositive : QI := ⟨((314775733155 : Rat) / 1099511627776), ((19673483325 : Rat) / 68719476736)⟩
theorem q11EdgeS003G002082P08LogPositive_exact : logPos q11EdgeS003G002082P08LogArgument q11EdgeS003G002082P08LogK = q11EdgeS003G002082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082P08LogArgument q11EdgeS003G002082P08LogK q11EdgeS003G002082P08LogDown q11EdgeS003G002082P08LogUp q11EdgeS003G002082P08LogY q11EdgeS003G002082P08LogH0 q11EdgeS003G002082P08LogP6 q11EdgeS003G002082P08LogPositive
    q11EdgeS003G002082P08LogDown_exact q11EdgeS003G002082P08LogUp_exact q11EdgeS003G002082P08LogY_exact q11EdgeS003G002082P08LogH0_exact q11EdgeS003G002082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P08LogDown = N3.frac (1463971529141) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082P08LogUp = N3.frac (731985764571) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G002082P08LogY = N3.frac (364459901365) (2563483156917) := rfl
  have hBridge7 : q11EdgeS003G002082P08LogH0 = N3.frac (45240588990232668371035061782726567037901246909851031946639003290144215999313786009965473509658835682498939654444575719808588) (44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313) := rfl
  have hBridge8 : q11EdgeS003G002082P08LogP6 = N3.frac (5492841149754373257937862693090055370597028213102127540452968352863237372621294702015212482509906143306599713198227841174843187578369140625) (80531468694890048228855060053446674454411517291225733056735604801042301876918901611566115211823396528441230812912719430600722433443676803268531382161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1463971529141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1463971529140 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2563483156917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2563483156916 rfl
  have hInt15 : (0 : Int) * 2563483156917 ≤ (364459901365 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364459901365 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G002082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364459901365 : Int) * (45240588990232668371035061782726567037901246909851031946639003290144215999313786009965473509658835682498939654444575719808588 : Int) * (115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021 : Int) = (16488380601074703262908193840289205683398548665374818150115515082387871439735157356876733382385779627644306003175957250700711859159922620 : Int) * 2563483156917 * 44934106825731440765571305536358308963390222054154570478734994005660674576751748821514573466511699571192407788693567189859313 := rfl
  have hBridge21 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogH0) = N3.frac (16488380601074703262908193840289205683398548665374818150115515082387871439735157356876733382385779627644306003175957250700711859159922620) (115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (16488380601074703262908193840289205683398548665374818150115515082387871439735157356876733382385779627644306003175957250700711859159922620 : Int) * (115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021 : Int) = (32976761202149406525816387680578411366797097330749636300231030164775742879470314713753466764771559255288612006351914501401423718319845240 : Int) * 1 * 115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogH0)) = N3.frac (32976761202149406525816387680578411366797097330749636300231030164775742879470314713753466764771559255288612006351914501401423718319845240) (115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80531468694890048228855060053446674454411517291225733056735604801042301876918901611566115211823396528441230812912719430600722433443676803268531382161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (206441063601139298699911753838239099777110014943155274640748112465971221707504580280405623903670776696610024741390552213939826637425059031354657571624365657557637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364459901365 : Int) * (5492841149754373257937862693090055370597028213102127540452968352863237372621294702015212482509906143306599713198227841174843187578369140625 : Int) * (206441063601139298699911753838239099777110014943155274640748112465971221707504580280405623903670776696610024741390552213939826637425059031354657571624365657557637 : Int) = (2001920343653092071565427140422514847430181423709323604065138893306002008160138818595061408105077180624930886425763407687380233864154610199747314453125 : Int) * 2563483156917 * 80531468694890048228855060053446674454411517291225733056735604801042301876918901611566115211823396528441230812912719430600722433443676803268531382161 := rfl
  have hBridge31 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogP6) = N3.frac (2001920343653092071565427140422514847430181423709323604065138893306002008160138818595061408105077180624930886425763407687380233864154610199747314453125) (206441063601139298699911753838239099777110014943155274640748112465971221707504580280405623903670776696610024741390552213939826637425059031354657571624365657557637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2563483156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (364459901365 : Int) * (364459901365 : Int) * (6571445895797148444944889 : Int) = (132831019702985528863225 : Int) * 2563483156917 * 2563483156917 := rfl
  have hBridge36 : (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) = N3.frac (132831019702985528863225) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G002082P08LogY ^ 2) = (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogY) := pow_two q11EdgeS003G002082P08LogY
  have hBridge38 : (q11EdgeS003G002082P08LogY ^ 2) = N3.frac (132831019702985528863225) (6571445895797148444944889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6571445895797148444944889 - (132831019702985528863225 : Int) * 1) * (6571445895797148444944889 : Int) = (6438614876094162916081664 : Int) * 1 * 6571445895797148444944889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G002082P08LogY ^ 2)) = N3.frac (6438614876094162916081664) (6571445895797148444944889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (206441063601139298699911753838239099777110014943155274640748112465971221707504580280405623903670776696610024741390552213939826637425059031354657571624365657557637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6571445895797148444944889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202268195495469256116293520654388525839558032658076603309039987397283601648186019001475607529898569688240097539557965347433296589564941294527503553893061950963712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6438614876094162916081664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2001920343653092071565427140422514847430181423709323604065138893306002008160138818595061408105077180624930886425763407687380233864154610199747314453125 : Int) * 6571445895797148444944889 * (202268195495469256116293520654388525839558032658076603309039987397283601648186019001475607529898569688240097539557965347433296589564941294527503553893061950963712 : Int) = (2001920343653092071565427140422514847430181423709323604065138893306002008160138818595061408105077180624930886425763407687380233864154610199747314453125 : Int) * 206441063601139298699911753838239099777110014943155274640748112465971221707504580280405623903670776696610024741390552213939826637425059031354657571624365657557637 * (6438614876094162916081664 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogP6) / ((1 : Rat) - (q11EdgeS003G002082P08LogY ^ 2))) = N3.frac (2001920343653092071565427140422514847430181423709323604065138893306002008160138818595061408105077180624930886425763407687380233864154610199747314453125) (202268195495469256116293520654388525839558032658076603309039987397283601648186019001475607529898569688240097539557965347433296589564941294527503553893061950963712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (202268195495469256116293520654388525839558032658076603309039987397283601648186019001475607529898569688240097539557965347433296589564941294527503553893061950963712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2001920343653092071565427140422514847430181423709323604065138893306002008160138818595061408105077180624930886425763407687380233864154610199747314453125 : Int) * (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Int) = (2001920343653092071565427140422514847430181423709323604065138893306002008160138818595061408105077180624930886425763407687380233864154610199747314453125 : Int) * 1 * 202268195495469256116293520654388525839558032658076603309039987397283601648186019001475607529898569688240097539557965347433296589564941294527503553893061950963712 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogP6) / ((1 : Rat) - (q11EdgeS003G002082P08LogY ^ 2)))) = N3.frac (2001920343653092071565427140422514847430181423709323604065138893306002008160138818595061408105077180624930886425763407687380233864154610199747314453125) (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G002082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G002082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G002082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G002082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((731985764571 : Int) * 1099511627776 - (1463971529141 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G002082P08LogUp - q11EdgeS003G002082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1463971529141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1463971529141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1463971529141 : Int) = (1 : Int) * 1099511627776 * (1463971529141 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G002082P08LogUp - q11EdgeS003G002082P08LogDown) / q11EdgeS003G002082P08LogDown) = N3.frac (1) (1463971529141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((32976761202149406525816387680578411366797097330749636300231030164775742879470314713753466764771559255288612006351914501401423718319845240 : Int) * 101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 - (2001920343653092071565427140422514847430181423709323604065138893306002008160138818595061408105077180624930886425763407687380233864154610199747314453125 : Int) * 115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021) * (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Int) = (28953363440029534205812717870849289930916752326916602598806280954859957408584446346296428528262695366342288020381348014883953719977359244953044756391160642139515 : Int) * 115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021 * 101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogP6) / ((1 : Rat) - (q11EdgeS003G002082P08LogY ^ 2))))) = N3.frac (28953363440029534205812717870849289930916752326916602598806280954859957408584446346296428528262695366342288020381348014883953719977359244953044756391160642139515) (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G002082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((28953363440029534205812717870849289930916752326916602598806280954859957408584446346296428528262695366342288020381348014883953719977359244953044756391160642139515 : Int) * 1 + (0 : Int) * 101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856) * (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Int) = (28953363440029534205812717870849289930916752326916602598806280954859957408584446346296428528262695366342288020381348014883953719977359244953044756391160642139515 : Int) * 101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogP6) / ((1 : Rat) - (q11EdgeS003G002082P08LogY ^ 2))))) + ((q11EdgeS003G002082P08LogK : Rat) * L2.lo)) = N3.frac (28953363440029534205812717870849289930916752326916602598806280954859957408584446346296428528262695366342288020381348014883953719977359244953044756391160642139515) (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((32976761202149406525816387680578411366797097330749636300231030164775742879470314713753466764771559255288612006351914501401423718319845240 : Int) * 101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 + (2001920343653092071565427140422514847430181423709323604065138893306002008160138818595061408105077180624930886425763407687380233864154610199747314453125 : Int) * 115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021) * (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Int) = (28953363444033374893118902013980144211761782021776965446224928162990235195196450362616706165452818182552442381631209787735480535352119712681353976790655271045765 : Int) * 115187826018871751741349517641412957785135224210353794866311754450272097432291375884376813159256135796475388708182604678990603998332818021 * 101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogP6) / ((1 : Rat) - (q11EdgeS003G002082P08LogY ^ 2))))) = N3.frac (28953363444033374893118902013980144211761782021776965446224928162990235195196450362616706165452818182552442381631209787735480535352119712681353976790655271045765) (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1463971529141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1280178452502969975419579244648028644554164763658712679171139160742301276254341892414402579303155504355949984427582059160970231579524944902072807303120645259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((28953363444033374893118902013980144211761782021776965446224928162990235195196450362616706165452818182552442381631209787735480535352119712681353976790655271045765 : Int) * 1463971529141 + (1 : Int) * 101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856) * (1280178452502969975419579244648028644554164763658712679171139160742301276254341892414402579303155504355949984427582059160970231579524944902072807303120645259264 : Int) = (366498271444334897524538380145563039071798361998209823614086323065880886678719862490387942444011446417147729555683196555100831993096413897813339158909129301739 : Int) * 101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 * 1463971529141 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogP6) / ((1 : Rat) - (q11EdgeS003G002082P08LogY ^ 2))))) + ((q11EdgeS003G002082P08LogUp - q11EdgeS003G002082P08LogDown) / q11EdgeS003G002082P08LogDown)) = N3.frac (366498271444334897524538380145563039071798361998209823614086323065880886678719862490387942444011446417147729555683196555100831993096413897813339158909129301739) (1280178452502969975419579244648028644554164763658712679171139160742301276254341892414402579303155504355949984427582059160970231579524944902072807303120645259264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G002082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1280178452502969975419579244648028644554164763658712679171139160742301276254341892414402579303155504355949984427582059160970231579524944902072807303120645259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1280178452502969975419579244648028644554164763658712679171139160742301276254341892414402579303155504355949984427582059160970231579524944902072807303120645259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((366498271444334897524538380145563039071798361998209823614086323065880886678719862490387942444011446417147729555683196555100831993096413897813339158909129301739 : Int) * 1 + (0 : Int) * 1280178452502969975419579244648028644554164763658712679171139160742301276254341892414402579303155504355949984427582059160970231579524944902072807303120645259264) * (1280178452502969975419579244648028644554164763658712679171139160742301276254341892414402579303155504355949984427582059160970231579524944902072807303120645259264 : Int) = (366498271444334897524538380145563039071798361998209823614086323065880886678719862490387942444011446417147729555683196555100831993096413897813339158909129301739 : Int) * 1280178452502969975419579244648028644554164763658712679171139160742301276254341892414402579303155504355949984427582059160970231579524944902072807303120645259264 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogP6) / ((1 : Rat) - (q11EdgeS003G002082P08LogY ^ 2))))) + ((q11EdgeS003G002082P08LogUp - q11EdgeS003G002082P08LogDown) / q11EdgeS003G002082P08LogDown)) + ((q11EdgeS003G002082P08LogK : Rat) * L2.hi)) = N3.frac (366498271444334897524538380145563039071798361998209823614086323065880886678719862490387942444011446417147729555683196555100831993096413897813339158909129301739) (1280178452502969975419579244648028644554164763658712679171139160742301276254341892414402579303155504355949984427582059160970231579524944902072807303120645259264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (314775733155 : Int) * 101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 ≤ (28953363440029534205812717870849289930916752326916602598806280954859957408584446346296428528262695366342288020381348014883953719977359244953044756391160642139515 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24398324763832374599505916832774123357761303035625311074906366301355064666999226588929775383403502132185541685002114675523994049529692542748101975505005141032960 rfl
  have hInt114 : (28953363440029534205812717870849289930916752326916602598806280954859957408584446346296428528262695366342288020381348014883953719977359244953044756391160642139515 : Int) * 1099511627776 < ((314775733155 : Int)+1) * 101134097747734628058146760327194262919779016329038301654519993698641800824093009500737803764949284844120048769778982673716648294782470647263751776946530975481856 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76735772983902253458640843494420139562017713293412990579613627397286736157093782911808028381545782711934507084776867998192654245252778104515649801441525834448895 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogP6) / ((1 : Rat) - (q11EdgeS003G002082P08LogY ^ 2))))) + ((q11EdgeS003G002082P08LogK : Rat) * L2.lo))) = N3.frac (314775733155) 1099511627776 := root129_rdn_cert (314775733155 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1280178452502969975419579244648028644554164763658712679171139160742301276254341892414402579303155504355949984427582059160970231579524944902072807303120645259264 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((314775733200 : Int)-1) * 1280178452502969975419579244648028644554164763658712679171139160742301276254341892414402579303155504355949984427582059160970231579524944902072807303120645259264 < (366498271444334897524538380145563039071798361998209823614086323065880886678719862490387942444011446417147729555683196555100831993096413897813339158909129301739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667391013106282862668483634363133186580349769344911394425907271931552754744583502630908815337508616467081684937272050883548031632928291898096538783097110396927 rfl
  have hInt118 : (366498271444334897524538380145563039071798361998209823614086323065880886678719862490387942444011446417147729555683196555100831993096413897813339158909129301739 : Int) * 1099511627776 ≤ (314775733200 : Int) * 1280178452502969975419579244648028644554164763658712679171139160742301276254341892414402579303155504355949984427582059160970231579524944902072807303120645259264 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 612787439396687112751095610284895457973814994313801284745231888810748521509758389783493763965646887888868299490310008277422199946596653003976268520023534862336 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogP6) / ((1 : Rat) - (q11EdgeS003G002082P08LogY ^ 2))))) + ((q11EdgeS003G002082P08LogUp - q11EdgeS003G002082P08LogDown) / q11EdgeS003G002082P08LogDown)) + ((q11EdgeS003G002082P08LogK : Rat) * L2.hi))) = N3.frac (314775733200) 1099511627776 := root129_rup_cert (314775733200 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G002082P08LogPositive.lo = N3.frac (314775733155) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G002082P08LogPositive.hi = N3.frac (19673483325) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (314775733155 : Int) * 1099511627776 = (314775733155 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogP6) / ((1 : Rat) - (q11EdgeS003G002082P08LogY ^ 2))))) + ((q11EdgeS003G002082P08LogK : Rat) * L2.lo))) = q11EdgeS003G002082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (314775733200 : Int) * 68719476736 = (19673483325 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G002082P08LogY * q11EdgeS003G002082P08LogP6) / ((1 : Rat) - (q11EdgeS003G002082P08LogY ^ 2))))) + ((q11EdgeS003G002082P08LogUp - q11EdgeS003G002082P08LogDown) / q11EdgeS003G002082P08LogDown)) + ((q11EdgeS003G002082P08LogK : Rat) * L2.hi))) = q11EdgeS003G002082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G002082P08LogValue : QI := ⟨((314775733155 : Rat) / 1099511627776), ((19673483325 : Rat) / 68719476736)⟩
theorem q11EdgeS003G002082P08LogValue_exact : logI q11EdgeS003G002082P08LogArgument = q11EdgeS003G002082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082P08LogArgument q11EdgeS003G002082P08LogK q11EdgeS003G002082P08LogPositive q11EdgeS003G002082P08LogValue q11EdgeS003G002082P08LogK_exact q11EdgeS003G002082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P08LogArgument = N3.frac (33880658501724646355950357176544948802481281) (25445971617497494354832848259288682025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt7 : (0 : Int) * 25445971617497494354832848259288682025000000 < (33880658501724646355950357176544948802481281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33880658501724646355950357176544948802481280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P08LogPositive.lo = N3.frac (314775733155) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G002082P08LogPositive.hi = N3.frac (19673483325) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G002082P08LogValue.lo = N3.frac (314775733155) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G002082P08LogValue.hi = N3.frac (19673483325) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (314775733155 : Int) * 1099511627776 = (314775733155 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G002082P08LogPositive.lo = q11EdgeS003G002082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19673483325 : Int) * 68719476736 = (19673483325 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G002082P08LogPositive.hi = q11EdgeS003G002082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082P08AtanMagnitude : Rat := ((5719831084262549492159 : Rat) / 1078976769550000000000)
def q11EdgeS003G002082P08AtanReduced : Rat := ((1078976769550000000000 : Rat) / 5719831084262549492159)
def q11EdgeS003G002082P08AtanRatio : Rat := ((-1403924006062549492159 : Rat) / 23958301106600197968636)
def q11EdgeS003G002082P08AtanDown : Rat := ((-16107473171 : Rat) / 274877906944)
def q11EdgeS003G002082P08AtanUp : Rat := ((-64429892683 : Rat) / 1099511627776)
def q11EdgeS003G002082P08AtanIndex : Nat := 1
theorem q11EdgeS003G002082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082P08AtanArgument = q11EdgeS003G002082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082P08AtanArgument = N3.frac (5719831084262549492159) (1078976769550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (0 : Int) * 1078976769550000000000 ≤ (5719831084262549492159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5719831084262549492159 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082P08AtanMagnitude = N3.frac (5719831084262549492159) (1078976769550000000000) := rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5719831084262549492159 : Int) * 1078976769550000000000 = (5719831084262549492159 : Int) * 1078976769550000000000 := rfl
  have hBridge11 : q11EdgeS003G002082P08AtanArgument = q11EdgeS003G002082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082P08AtanMagnitude = q11EdgeS003G002082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G002082P08AtanMagnitude = N3.frac (5719831084262549492159) (1078976769550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (1 : Int) * 1078976769550000000000 < (5719831084262549492159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4640854314712549492158 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5719831084262549492159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5719831084262549492159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1078976769550000000000 * (5719831084262549492159 : Int) = (1078976769550000000000 : Int) * 1 * (5719831084262549492159 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082P08AtanMagnitude) = N3.frac (1078976769550000000000) (5719831084262549492159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082P08AtanReduced = N3.frac (1078976769550000000000) (5719831084262549492159) := rfl
  have hInt14 : (5719831084262549492159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5719831084262549492159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1078976769550000000000 : Int) * 5719831084262549492159 = (1078976769550000000000 : Int) * 5719831084262549492159 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082P08AtanMagnitude) = q11EdgeS003G002082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082P08AtanIndex_exact : atIdx q11EdgeS003G002082P08AtanReduced = q11EdgeS003G002082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G002082P08AtanReduced = N3.frac (1078976769550000000000) (5719831084262549492159) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5719831084262549492159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5719831084262549492158 rfl
  have hInt12 : (1 : Int) * 5719831084262549492159 ≤ (1078976769550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2911983072137450507841 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G002082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5719831084262549492159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5719831084262549492158 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1078976769550000000000 : Int) * 8 < (3 : Int) * 5719831084262549492159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8527679096387648476476 rfl
  have hBridge25 : q11EdgeS003G002082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G002082P08AtanIndex]
theorem q11EdgeS003G002082P08AtanRatio_exact : (q11EdgeS003G002082P08AtanReduced - (q11EdgeS003G002082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082P08AtanReduced * ((q11EdgeS003G002082P08AtanIndex : Rat) / 4)) = q11EdgeS003G002082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G002082P08AtanReduced = N3.frac (1078976769550000000000) (5719831084262549492159) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G002082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G002082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G002082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5719831084262549492159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22879324337050197968636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1078976769550000000000 : Int) * 4 - (1 : Int) * 5719831084262549492159) * (22879324337050197968636 : Int) = (-1403924006062549492159 : Int) * 5719831084262549492159 * 4 := rfl
  have hBridge16 : (q11EdgeS003G002082P08AtanReduced - ((q11EdgeS003G002082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1403924006062549492159) (22879324337050197968636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5719831084262549492159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5719831084262549492159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078976769550000000000 : Int) * (1 : Int) * (5719831084262549492159 : Int) = (269744192387500000000 : Int) * 5719831084262549492159 * 4 := rfl
  have hBridge22 : (q11EdgeS003G002082P08AtanReduced * ((q11EdgeS003G002082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (269744192387500000000) (5719831084262549492159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5719831084262549492159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5719831084262549492159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5719831084262549492159 + (269744192387500000000 : Int) * 1) * (5719831084262549492159 : Int) = (5989575276650049492159 : Int) * 1 * 5719831084262549492159 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082P08AtanReduced * ((q11EdgeS003G002082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5989575276650049492159) (5719831084262549492159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22879324337050197968636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5719831084262549492159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23958301106600197968636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5989575276650049492159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1403924006062549492159 : Int) * 5719831084262549492159 * (23958301106600197968636 : Int) = (-1403924006062549492159 : Int) * 22879324337050197968636 * (5989575276650049492159 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P08AtanReduced - ((q11EdgeS003G002082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P08AtanReduced * ((q11EdgeS003G002082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1403924006062549492159) (23958301106600197968636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082P08AtanRatio = N3.frac (-1403924006062549492159) (23958301106600197968636) := rfl
  have hInt35 : (23958301106600197968636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23958301106600197968636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1403924006062549492159 : Int) * 23958301106600197968636 = (-1403924006062549492159 : Int) * 23958301106600197968636 := rfl
  have hBridge38 : ((q11EdgeS003G002082P08AtanReduced - ((q11EdgeS003G002082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P08AtanReduced * ((q11EdgeS003G002082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082P08AtanDown_exact : rdn q11EdgeS003G002082P08AtanRatio = q11EdgeS003G002082P08AtanDown := by
  have hBridge1 : q11EdgeS003G002082P08AtanRatio = N3.frac (-1403924006062549492159) (23958301106600197968636) := rfl
  have hInt2 : 0 < (23958301106600197968636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-64429892684 : Int) * 23958301106600197968636 ≤ (-1403924006062549492159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9572514616068039250640 rfl
  have hInt4 : (-1403924006062549492159 : Int) * 1099511627776 < ((-64429892684 : Int)+1) * 23958301106600197968636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14385786490532158717995 rfl
  have hBridge5 : (rdn q11EdgeS003G002082P08AtanRatio) = N3.frac (-64429892684) 1099511627776 := root129_rdn_cert (-64429892684 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64429892684 : Int) * 274877906944 = (-16107473171 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082P08AtanRatio) = q11EdgeS003G002082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082P08AtanUp_exact : rup q11EdgeS003G002082P08AtanRatio = q11EdgeS003G002082P08AtanUp := by
  have hBridge1 : q11EdgeS003G002082P08AtanRatio = N3.frac (-1403924006062549492159) (23958301106600197968636) := rfl
  have hInt2 : 0 < (23958301106600197968636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-64429892683 : Int)-1) * 23958301106600197968636 < (-1403924006062549492159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9572514616068039250639 rfl
  have hInt4 : (-1403924006062549492159 : Int) * 1099511627776 ≤ (-64429892683 : Int) * 23958301106600197968636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14385786490532158717996 rfl
  have hBridge5 : (rup q11EdgeS003G002082P08AtanRatio) = N3.frac (-64429892683) 1099511627776 := root129_rup_cert (-64429892683 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P08AtanUp = N3.frac (-64429892683) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64429892683 : Int) * 1099511627776 = (-64429892683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082P08AtanRatio) = q11EdgeS003G002082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082P08AtanH0 : Rat := ((8523250168108618341866474793533608247472719911162833968140652784685549278421359590434926952475490495079594789814567533 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G002082P08AtanH1 : Rat := ((37567056478581043100553232782437912349577304180537054315414492712810486257191271102231246268827 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G002082P08AtanH2 : Rat := ((298200646517575821972204195149221925384602037996722621678466440764408733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G002082P08AtanH3 : Rat := ((563684854553213701920942582164182465139884145455 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G002082P08AtanH4 : Rat := ((828801444757467194453327 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G002082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P08AtanP1 : Rat := ((259450691954484795241 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G002082P08AtanP2 : Rat := ((67314661555660961259583147408253696248081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G002082P08AtanP3 : Rat := ((17464835519298192312195345099296734497850071970702003224182521 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G002082P08AtanP4 : Rat := ((4531263660353179785005049006123215693806315627478733391270997882034386376296182561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G002082P08AtanP5 : Rat := ((1175639492106844066301980379961336145660781096432654889776691042802685981266366539013741438706039992201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G002082P08AtanP6 : Rat := ((305020479716139758732132918568372787315161617556992741589737404763189828699612349200242702638201057058835394836928721915441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G002082P08AtanH6_exact : hsum (-q11EdgeS003G002082P08AtanDown ^ 2) 6 0 = q11EdgeS003G002082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge8 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (-259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082P08AtanH5_exact : hsum (-q11EdgeS003G002082P08AtanDown ^ 2) 5 1 = q11EdgeS003G002082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge8 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (-259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-259450691954484795241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH6)) = q11EdgeS003G002082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P08AtanDown ^ 2) 5 0 q11EdgeS003G002082P08AtanH6 q11EdgeS003G002082P08AtanH5 q11EdgeS003G002082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f133f92ab2583fd9 : q11EdgeS003G002082P08AtanH4 = N3.frac (828801444757467194453327) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanH4_exact : hsum (-q11EdgeS003G002082P08AtanDown ^ 2) 4 2 = q11EdgeS003G002082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge8 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (-259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P08AtanH4 = N3.frac (828801444757467194453327) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f133f92ab2583fd9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-259450691954484795241 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-259450691954484795241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH5) = N3.frac (-259450691954484795241) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-259450691954484795241 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828801444757467194453327 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH5)) = N3.frac (828801444757467194453327) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828801444757467194453327 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828801444757467194453327 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH5)) = q11EdgeS003G002082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P08AtanDown ^ 2) 4 1 q11EdgeS003G002082P08AtanH5 q11EdgeS003G002082P08AtanH4 q11EdgeS003G002082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1c0afe1ec1cba55d : q11EdgeS003G002082P08AtanH3 = N3.frac (563684854553213701920942582164182465139884145455) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanH3_exact : hsum (-q11EdgeS003G002082P08AtanDown ^ 2) 3 3 = q11EdgeS003G002082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge8 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (-259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P08AtanH3 = N3.frac (563684854553213701920942582164182465139884145455) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1c0afe1ec1cba55d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P08AtanH4 = N3.frac (828801444757467194453327) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f133f92ab2583fd9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-259450691954484795241 : Int) * (828801444757467194453327 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-215033108335201568305523105402515552526216807 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH4) = N3.frac (-215033108335201568305523105402515552526216807) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-215033108335201568305523105402515552526216807 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563684854553213701920942582164182465139884145455 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH4)) = N3.frac (563684854553213701920942582164182465139884145455) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563684854553213701920942582164182465139884145455 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563684854553213701920942582164182465139884145455 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH4)) = q11EdgeS003G002082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P08AtanDown ^ 2) 3 2 q11EdgeS003G002082P08AtanH4 q11EdgeS003G002082P08AtanH3 q11EdgeS003G002082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_433e3a17d1eb2979 : q11EdgeS003G002082P08AtanH2 = N3.frac (298200646517575821972204195149221925384602037996722621678466440764408733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanH2_exact : hsum (-q11EdgeS003G002082P08AtanDown ^ 2) 2 4 = q11EdgeS003G002082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge8 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (-259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P08AtanH2 = N3.frac (298200646517575821972204195149221925384602037996722621678466440764408733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_433e3a17d1eb2979
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P08AtanH3 = N3.frac (563684854553213701920942582164182465139884145455) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1c0afe1ec1cba55d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-259450691954484795241 : Int) * (563684854553213701920942582164182465139884145455 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-146248425558094414212733627130347904937323872081449198402077935779655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH3) = N3.frac (-146248425558094414212733627130347904937323872081449198402077935779655) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-146248425558094414212733627130347904937323872081449198402077935779655 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298200646517575821972204195149221925384602037996722621678466440764408733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH3)) = N3.frac (298200646517575821972204195149221925384602037996722621678466440764408733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298200646517575821972204195149221925384602037996722621678466440764408733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298200646517575821972204195149221925384602037996722621678466440764408733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH3)) = q11EdgeS003G002082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P08AtanDown ^ 2) 2 3 q11EdgeS003G002082P08AtanH3 q11EdgeS003G002082P08AtanH2 q11EdgeS003G002082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a19ecc558646a104 : q11EdgeS003G002082P08AtanH1 = N3.frac (37567056478581043100553232782437912349577304180537054315414492712810486257191271102231246268827) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanH1_exact : hsum (-q11EdgeS003G002082P08AtanDown ^ 2) 1 5 = q11EdgeS003G002082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge8 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (-259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P08AtanH1 = N3.frac (37567056478581043100553232782437912349577304180537054315414492712810486257191271102231246268827) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a19ecc558646a104
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P08AtanH2 = N3.frac (298200646517575821972204195149221925384602037996722621678466440764408733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_433e3a17d1eb2979
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-259450691954484795241 : Int) * (298200646517575821972204195149221925384602037996722621678466440764408733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-77368364080259773687643539367396066653831734409447596341382791258480162435191228037937239653 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH2) = N3.frac (-77368364080259773687643539367396066653831734409447596341382791258480162435191228037937239653) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-77368364080259773687643539367396066653831734409447596341382791258480162435191228037937239653 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37567056478581043100553232782437912349577304180537054315414492712810486257191271102231246268827 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH2)) = N3.frac (37567056478581043100553232782437912349577304180537054315414492712810486257191271102231246268827) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37567056478581043100553232782437912349577304180537054315414492712810486257191271102231246268827 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37567056478581043100553232782437912349577304180537054315414492712810486257191271102231246268827 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH2)) = q11EdgeS003G002082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P08AtanDown ^ 2) 1 4 q11EdgeS003G002082P08AtanH2 q11EdgeS003G002082P08AtanH1 q11EdgeS003G002082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_51622c404549b278 : q11EdgeS003G002082P08AtanH0 = N3.frac (8523250168108618341866474793533608247472719911162833968140652784685549278421359590434926952475490495079594789814567533) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanH0_exact : hsum (-q11EdgeS003G002082P08AtanDown ^ 2) 0 6 = q11EdgeS003G002082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge8 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (-259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P08AtanH0 = N3.frac (8523250168108618341866474793533608247472719911162833968140652784685549278421359590434926952475490495079594789814567533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_51622c404549b278
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P08AtanH1 = N3.frac (37567056478581043100553232782437912349577304180537054315414492712810486257191271102231246268827) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a19ecc558646a104
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-259450691954484795241 : Int) * (37567056478581043100553232782437912349577304180537054315414492712810486257191271102231246268827 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-9746798798061062542704828153743117189861124597339325886899505671414842718505082599475083348024048382590584336252307 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH1) = N3.frac (-9746798798061062542704828153743117189861124597339325886899505671414842718505082599475083348024048382590584336252307) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-9746798798061062542704828153743117189861124597339325886899505671414842718505082599475083348024048382590584336252307 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8523250168108618341866474793533608247472719911162833968140652784685549278421359590434926952475490495079594789814567533 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH1)) = N3.frac (8523250168108618341866474793533608247472719911162833968140652784685549278421359590434926952475490495079594789814567533) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8523250168108618341866474793533608247472719911162833968140652784685549278421359590434926952475490495079594789814567533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8523250168108618341866474793533608247472719911162833968140652784685549278421359590434926952475490495079594789814567533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P08AtanDown ^ 2)) * q11EdgeS003G002082P08AtanH1)) = q11EdgeS003G002082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P08AtanDown ^ 2) 0 5 q11EdgeS003G002082P08AtanH1 q11EdgeS003G002082P08AtanH0 q11EdgeS003G002082P08AtanH1_exact hBridge33
theorem q11EdgeS003G002082P08AtanP0_exact : (q11EdgeS003G002082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G002082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6af0faf77033a487 : q11EdgeS003G002082P08AtanP1 = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanP1_exact : (q11EdgeS003G002082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G002082P08AtanP1 = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6af0faf77033a487
  have hBridge2 : q11EdgeS003G002082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge10 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (259450691954484795241 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P08AtanP0 * (q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259450691954484795241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (259450691954484795241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P08AtanP0 * (q11EdgeS003G002082P08AtanDown ^ 2)) = q11EdgeS003G002082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P08AtanDown ^ 2) 0 q11EdgeS003G002082P08AtanP0 q11EdgeS003G002082P08AtanP1 q11EdgeS003G002082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_01d5a52515707eb3 : q11EdgeS003G002082P08AtanP2 = N3.frac (67314661555660961259583147408253696248081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanP2_exact : (q11EdgeS003G002082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G002082P08AtanP2 = N3.frac (67314661555660961259583147408253696248081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_01d5a52515707eb3
  have hBridge2 : q11EdgeS003G002082P08AtanP1 = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6af0faf77033a487
  have hBridge3 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge10 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259450691954484795241 : Int) * (259450691954484795241 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (67314661555660961259583147408253696248081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P08AtanP1 * (q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (67314661555660961259583147408253696248081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67314661555660961259583147408253696248081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (67314661555660961259583147408253696248081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P08AtanP1 * (q11EdgeS003G002082P08AtanDown ^ 2)) = q11EdgeS003G002082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P08AtanDown ^ 2) 1 q11EdgeS003G002082P08AtanP1 q11EdgeS003G002082P08AtanP2 q11EdgeS003G002082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e648d9b10bbdc2ac : q11EdgeS003G002082P08AtanP3 = N3.frac (17464835519298192312195345099296734497850071970702003224182521) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanP3_exact : (q11EdgeS003G002082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G002082P08AtanP3 = N3.frac (17464835519298192312195345099296734497850071970702003224182521) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e648d9b10bbdc2ac
  have hBridge2 : q11EdgeS003G002082P08AtanP2 = N3.frac (67314661555660961259583147408253696248081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_01d5a52515707eb3
  have hBridge3 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge10 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67314661555660961259583147408253696248081 : Int) * (259450691954484795241 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (17464835519298192312195345099296734497850071970702003224182521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P08AtanP2 * (q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (17464835519298192312195345099296734497850071970702003224182521) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17464835519298192312195345099296734497850071970702003224182521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (17464835519298192312195345099296734497850071970702003224182521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P08AtanP2 * (q11EdgeS003G002082P08AtanDown ^ 2)) = q11EdgeS003G002082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P08AtanDown ^ 2) 2 q11EdgeS003G002082P08AtanP2 q11EdgeS003G002082P08AtanP3 q11EdgeS003G002082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9af644fac555d998 : q11EdgeS003G002082P08AtanP4 = N3.frac (4531263660353179785005049006123215693806315627478733391270997882034386376296182561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanP4_exact : (q11EdgeS003G002082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G002082P08AtanP4 = N3.frac (4531263660353179785005049006123215693806315627478733391270997882034386376296182561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9af644fac555d998
  have hBridge2 : q11EdgeS003G002082P08AtanP3 = N3.frac (17464835519298192312195345099296734497850071970702003224182521) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e648d9b10bbdc2ac
  have hBridge3 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge10 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17464835519298192312195345099296734497850071970702003224182521 : Int) * (259450691954484795241 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4531263660353179785005049006123215693806315627478733391270997882034386376296182561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P08AtanP3 * (q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (4531263660353179785005049006123215693806315627478733391270997882034386376296182561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4531263660353179785005049006123215693806315627478733391270997882034386376296182561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4531263660353179785005049006123215693806315627478733391270997882034386376296182561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P08AtanP3 * (q11EdgeS003G002082P08AtanDown ^ 2)) = q11EdgeS003G002082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P08AtanDown ^ 2) 3 q11EdgeS003G002082P08AtanP3 q11EdgeS003G002082P08AtanP4 q11EdgeS003G002082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0048664d543b2ea4 : q11EdgeS003G002082P08AtanP5 = N3.frac (1175639492106844066301980379961336145660781096432654889776691042802685981266366539013741438706039992201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanP5_exact : (q11EdgeS003G002082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G002082P08AtanP5 = N3.frac (1175639492106844066301980379961336145660781096432654889776691042802685981266366539013741438706039992201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0048664d543b2ea4
  have hBridge2 : q11EdgeS003G002082P08AtanP4 = N3.frac (4531263660353179785005049006123215693806315627478733391270997882034386376296182561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9af644fac555d998
  have hBridge3 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge10 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4531263660353179785005049006123215693806315627478733391270997882034386376296182561 : Int) * (259450691954484795241 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1175639492106844066301980379961336145660781096432654889776691042802685981266366539013741438706039992201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P08AtanP4 * (q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (1175639492106844066301980379961336145660781096432654889776691042802685981266366539013741438706039992201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1175639492106844066301980379961336145660781096432654889776691042802685981266366539013741438706039992201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1175639492106844066301980379961336145660781096432654889776691042802685981266366539013741438706039992201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P08AtanP4 * (q11EdgeS003G002082P08AtanDown ^ 2)) = q11EdgeS003G002082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P08AtanDown ^ 2) 4 q11EdgeS003G002082P08AtanP4 q11EdgeS003G002082P08AtanP5 q11EdgeS003G002082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_007e8f6e0543f4a4 : q11EdgeS003G002082P08AtanP6 = N3.frac (305020479716139758732132918568372787315161617556992741589737404763189828699612349200242702638201057058835394836928721915441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanP6_exact : (q11EdgeS003G002082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G002082P08AtanP6 = N3.frac (305020479716139758732132918568372787315161617556992741589737404763189828699612349200242702638201057058835394836928721915441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_007e8f6e0543f4a4
  have hBridge2 : q11EdgeS003G002082P08AtanP5 = N3.frac (1175639492106844066301980379961336145660781096432654889776691042802685981266366539013741438706039992201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0048664d543b2ea4
  have hBridge3 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16107473171 : Int) * (-16107473171 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (259450691954484795241 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P08AtanDown ^ 2) = (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanDown) := pow_two q11EdgeS003G002082P08AtanDown
  have hBridge10 : (q11EdgeS003G002082P08AtanDown ^ 2) = N3.frac (259450691954484795241) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1175639492106844066301980379961336145660781096432654889776691042802685981266366539013741438706039992201 : Int) * (259450691954484795241 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (305020479716139758732132918568372787315161617556992741589737404763189828699612349200242702638201057058835394836928721915441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P08AtanP5 * (q11EdgeS003G002082P08AtanDown ^ 2)) = N3.frac (305020479716139758732132918568372787315161617556992741589737404763189828699612349200242702638201057058835394836928721915441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (305020479716139758732132918568372787315161617556992741589737404763189828699612349200242702638201057058835394836928721915441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (305020479716139758732132918568372787315161617556992741589737404763189828699612349200242702638201057058835394836928721915441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P08AtanP5 * (q11EdgeS003G002082P08AtanDown ^ 2)) = q11EdgeS003G002082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P08AtanDown ^ 2) 5 q11EdgeS003G002082P08AtanP5 q11EdgeS003G002082P08AtanP6 q11EdgeS003G002082P08AtanP5_exact hBridge19
def q11EdgeS003G002082P08AtanSeries : QI := ⟨((-134851466934653811489874426885015108959736622644861626604506190478994501466836754615394267223371232846601484537733027834113844284042332913980205345018939 : Rat) / (45045 * 2 ^ 494)), ((-134851466932558388620530395813821218253241799312136863416805642034783779214295099647820839695666914586994798556702904062138726116723638216097632460991429 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G002082P08AtanShifted : QI := ⟨((40965647370080882037319675347917905586362419210434140177771251442558266393214812286533366707611530175459529745193450173291442543625691517054733017608539473548580277941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((40965647370280717135009479407813439544864766907873308946350067472520427473824395600708495727067400415289936806477587879636957413437000418754670968011007104441832124747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G002082P08AtanPositive : QI := ⟨((304165704852586547165172514849538293557478208439346494355457907203859389567702363854027706448846162232509865407397662555390958056265065993919275829518078533835175808693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((304165704852786382263960906123879014000844494005660922313430829509886735222456093459189748514982785147014641128154417416743460458204216780996756389799245702319223288139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G002082P08AtanValue : QI := ⟨((95131764705 : Rat) / 68719476736), ((761054117641 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_714df2987574621e : q11EdgeS003G002082P08AtanSeries.lo = N3.frac (-134851466934653811489874426885015108959736622644861626604506190478994501466836754615394267223371232846601484537733027834113844284042332913980205345018939) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c31d2492f882a4da : q11EdgeS003G002082P08AtanSeries.hi = N3.frac (-134851466932558388620530395813821218253241799312136863416805642034783779214295099647820839695666914586994798556702904062138726116723638216097632460991429) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanSeries_exact : atser q11EdgeS003G002082P08AtanRatio = q11EdgeS003G002082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082P08AtanRatio q11EdgeS003G002082P08AtanDown q11EdgeS003G002082P08AtanUp q11EdgeS003G002082P08AtanH0 q11EdgeS003G002082P08AtanP6 q11EdgeS003G002082P08AtanSeries
    q11EdgeS003G002082P08AtanDown_exact q11EdgeS003G002082P08AtanUp_exact q11EdgeS003G002082P08AtanH0_exact q11EdgeS003G002082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P08AtanDown = N3.frac (-16107473171) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G002082P08AtanUp = N3.frac (-64429892683) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082P08AtanH0 = N3.frac (8523250168108618341866474793533608247472719911162833968140652784685549278421359590434926952475490495079594789814567533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_51622c404549b278
  have hBridge7 : q11EdgeS003G002082P08AtanP6 = N3.frac (305020479716139758732132918568372787315161617556992741589737404763189828699612349200242702638201057058835394836928721915441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_007e8f6e0543f4a4
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-16107473171 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16107473170 rfl
  have hBridge11 : q11EdgeS003G002082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-16107473171 : Int) * (8523250168108618341866474793533608247472719911162833968140652784685549278421359590434926952475490495079594789814567533 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-137288023412530809755492748801190359132991164523452851554153033483748924673570458836274134108343755184560080586489530602765157143 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanH0) = N3.frac (-137288023412530809755492748801190359132991164523452851554153033483748924673570458836274134108343755184560080586489530602765157143) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G002082P08AtanDown) = N3.frac (16107473171) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-16107473171) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (16107473171 : Int) * (305020479716139758732132918568372787315161617556992741589737404763189828699612349200242702638201057058835394836928721915441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4913109193633270859464243961445992400805454876328223148598431136158247774159091732843192639433354446279031290841021308292285638133411 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G002082P08AtanDown) * q11EdgeS003G002082P08AtanP6) = N3.frac (4913109193633270859464243961445992400805454876328223148598431136158247774159091732843192639433354446279031290841021308292285638133411) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4913109193633270859464243961445992400805454876328223148598431136158247774159091732843192639433354446279031290841021308292285638133411 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4913109193633270859464243961445992400805454876328223148598431136158247774159091732843192639433354446279031290841021308292285638133411 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G002082P08AtanDown) * q11EdgeS003G002082P08AtanP6) / (13 : Rat)) = N3.frac (4913109193633270859464243961445992400805454876328223148598431136158247774159091732843192639433354446279031290841021308292285638133411) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-137288023412530809755492748801190359132991164523452851554153033483748924673570458836274134108343755184560080586489530602765157143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4913109193633270859464243961445992400805454876328223148598431136158247774159091732843192639433354446279031290841021308292285638133411 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-134851466934653811489874426885015108959736622644861626604506190478994501466836754615394267223371232846601484537733027834113844284042332913980205345018939 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanH0) - (((-q11EdgeS003G002082P08AtanDown) * q11EdgeS003G002082P08AtanP6) / (13 : Rat))) = N3.frac (-134851466934653811489874426885015108959736622644861626604506190478994501466836754615394267223371232846601484537733027834113844284042332913980205345018939) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-137288023412530809755492748801190359132991164523452851554153033483748924673570458836274134108343755184560080586489530602765157143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4913109193633270859464243961445992400805454876328223148598431136158247774159091732843192639433354446279031290841021308292285638133411 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-134851466934653777442027715006448052872525969824134289022703897524408081679708981038737192300865524243276493264586715120426998755764666448440733080480709 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanH0) + (((-q11EdgeS003G002082P08AtanDown) * q11EdgeS003G002082P08AtanP6) / (13 : Rat))) = N3.frac (-134851466934653777442027715006448052872525969824134289022703897524408081679708981038737192300865524243276493264586715120426998755764666448440733080480709) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-64429892683 : Int) * 274877906944 - (-16107473171 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G002082P08AtanUp - q11EdgeS003G002082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-134851466934653777442027715006448052872525969824134289022703897524408081679708981038737192300865524243276493264586715120426998755764666448440733080480709 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-134851466932558388620530395813821218253241799312136863416805642034783779214295099647820839695666914586994798556702904062138726116723638216097632460991429 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanH0) + (((-q11EdgeS003G002082P08AtanDown) * q11EdgeS003G002082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P08AtanUp - q11EdgeS003G002082P08AtanDown)) = N3.frac (-134851466932558388620530395813821218253241799312136863416805642034783779214295099647820839695666914586994798556702904062138726116723638216097632460991429) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G002082P08AtanSeries.lo = N3.frac (-134851466934653811489874426885015108959736622644861626604506190478994501466836754615394267223371232846601484537733027834113844284042332913980205345018939) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_714df2987574621e
  have hBridge53 : q11EdgeS003G002082P08AtanSeries.hi = N3.frac (-134851466932558388620530395813821218253241799312136863416805642034783779214295099647820839695666914586994798556702904062138726116723638216097632460991429) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c31d2492f882a4da
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-134851466934653811489874426885015108959736622644861626604506190478994501466836754615394267223371232846601484537733027834113844284042332913980205345018939 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-134851466934653811489874426885015108959736622644861626604506190478994501466836754615394267223371232846601484537733027834113844284042332913980205345018939 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanH0) - (((-q11EdgeS003G002082P08AtanDown) * q11EdgeS003G002082P08AtanP6) / (13 : Rat))) = q11EdgeS003G002082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-134851466932558388620530395813821218253241799312136863416805642034783779214295099647820839695666914586994798556702904062138726116723638216097632460991429 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-134851466932558388620530395813821218253241799312136863416805642034783779214295099647820839695666914586994798556702904062138726116723638216097632460991429 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G002082P08AtanDown * q11EdgeS003G002082P08AtanH0) + (((-q11EdgeS003G002082P08AtanDown) * q11EdgeS003G002082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P08AtanUp - q11EdgeS003G002082P08AtanDown)) = q11EdgeS003G002082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fcbc394890a09f87 : q11EdgeS003G002082P08AtanShifted.lo = N3.frac (40965647370080882037319675347917905586362419210434140177771251442558266393214812286533366707611530175459529745193450173291442543625691517054733017608539473548580277941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d719dc40e54baed : q11EdgeS003G002082P08AtanShifted.hi = N3.frac (40965647370280717135009479407813439544864766907873308946350067472520427473824395600708495727067400415289936806477587879636957413437000418754670968011007104441832124747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanShifted_exact : atanS q11EdgeS003G002082P08AtanReduced = q11EdgeS003G002082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082P08AtanReduced q11EdgeS003G002082P08AtanRatio q11EdgeS003G002082P08AtanIndex q11EdgeS003G002082P08AtanSeries q11EdgeS003G002082P08AtanShifted
    q11EdgeS003G002082P08AtanIndex_exact q11EdgeS003G002082P08AtanRatio_exact q11EdgeS003G002082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G002082P08AtanSeries.lo = N3.frac (-134851466934653811489874426885015108959736622644861626604506190478994501466836754615394267223371232846601484537733027834113844284042332913980205345018939) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_714df2987574621e
  have hBridge9 : q11EdgeS003G002082P08AtanSeries.hi = N3.frac (-134851466932558388620530395813821218253241799312136863416805642034783779214295099647820839695666914586994798556702904062138726116723638216097632460991429) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c31d2492f882a4da
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-134851466934653811489874426885015108959736622644861626604506190478994501466836754615394267223371232846601484537733027834113844284042332913980205345018939 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (40965647370080882037319675347917905586362419210434140177771251442558266393214812286533366707611530175459529745193450173291442543625691517054733017608539473548580277941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G002082P08AtanSeries.lo) = N3.frac (40965647370080882037319675347917905586362419210434140177771251442558266393214812286533366707611530175459529745193450173291442543625691517054733017608539473548580277941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-134851466932558388620530395813821218253241799312136863416805642034783779214295099647820839695666914586994798556702904062138726116723638216097632460991429 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (40965647370280717135009479407813439544864766907873308946350067472520427473824395600708495727067400415289936806477587879636957413437000418754670968011007104441832124747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G002082P08AtanSeries.hi) = N3.frac (40965647370280717135009479407813439544864766907873308946350067472520427473824395600708495727067400415289936806477587879636957413437000418754670968011007104441832124747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G002082P08AtanShifted.lo = N3.frac (40965647370080882037319675347917905586362419210434140177771251442558266393214812286533366707611530175459529745193450173291442543625691517054733017608539473548580277941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fcbc394890a09f87
  have hBridge21 : q11EdgeS003G002082P08AtanShifted.hi = N3.frac (40965647370280717135009479407813439544864766907873308946350067472520427473824395600708495727067400415289936806477587879636957413437000418754670968011007104441832124747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9d719dc40e54baed
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (40965647370080882037319675347917905586362419210434140177771251442558266393214812286533366707611530175459529745193450173291442543625691517054733017608539473548580277941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (40965647370080882037319675347917905586362419210434140177771251442558266393214812286533366707611530175459529745193450173291442543625691517054733017608539473548580277941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G002082P08AtanSeries.lo) = q11EdgeS003G002082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (40965647370280717135009479407813439544864766907873308946350067472520427473824395600708495727067400415289936806477587879636957413437000418754670968011007104441832124747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (40965647370280717135009479407813439544864766907873308946350067472520427473824395600708495727067400415289936806477587879636957413437000418754670968011007104441832124747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G002082P08AtanSeries.hi) = q11EdgeS003G002082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G002082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9e638f9116bb39bc : q11EdgeS003G002082P08AtanPositive.lo = N3.frac (304165704852586547165172514849538293557478208439346494355457907203859389567702363854027706448846162232509865407397662555390958056265065993919275829518078533835175808693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0eb59c246955f34 : q11EdgeS003G002082P08AtanPositive.hi = N3.frac (304165704852786382263960906123879014000844494005660922313430829509886735222456093459189748514982785147014641128154417416743460458204216780996756389799245702319223288139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G002082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P08AtanPositive_exact : atanP q11EdgeS003G002082P08AtanMagnitude = q11EdgeS003G002082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082P08AtanMagnitude q11EdgeS003G002082P08AtanReduced q11EdgeS003G002082P08AtanShifted q11EdgeS003G002082P08AtanPositive
    q11EdgeS003G002082P08AtanReduced_exact q11EdgeS003G002082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P08AtanMagnitude = N3.frac (5719831084262549492159) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (1 : Int) * 1078976769550000000000 < (5719831084262549492159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4640854314712549492158 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082P08AtanShifted.lo = N3.frac (40965647370080882037319675347917905586362419210434140177771251442558266393214812286533366707611530175459529745193450173291442543625691517054733017608539473548580277941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fcbc394890a09f87
  have hBridge24 : q11EdgeS003G002082P08AtanShifted.hi = N3.frac (40965647370280717135009479407813439544864766907873308946350067472520427473824395600708495727067400415289936806477587879636957413437000418754670968011007104441832124747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9d719dc40e54baed
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (40965647370280717135009479407813439544864766907873308946350067472520427473824395600708495727067400415289936806477587879636957413437000418754670968011007104441832124747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (304165704852586547165172514849538293557478208439346494355457907203859389567702363854027706448846162232509865407397662555390958056265065993919275829518078533835175808693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P08AtanShifted.hi) = N3.frac (304165704852586547165172514849538293557478208439346494355457907203859389567702363854027706448846162232509865407397662555390958056265065993919275829518078533835175808693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (40965647370080882037319675347917905586362419210434140177771251442558266393214812286533366707611530175459529745193450173291442543625691517054733017608539473548580277941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (304165704852786382263960906123879014000844494005660922313430829509886735222456093459189748514982785147014641128154417416743460458204216780996756389799245702319223288139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P08AtanShifted.lo) = N3.frac (304165704852786382263960906123879014000844494005660922313430829509886735222456093459189748514982785147014641128154417416743460458204216780996756389799245702319223288139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082P08AtanPositive.lo = N3.frac (304165704852586547165172514849538293557478208439346494355457907203859389567702363854027706448846162232509865407397662555390958056265065993919275829518078533835175808693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9e638f9116bb39bc
  have hBridge46 : q11EdgeS003G002082P08AtanPositive.hi = N3.frac (304165704852786382263960906123879014000844494005660922313430829509886735222456093459189748514982785147014641128154417416743460458204216780996756389799245702319223288139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e0eb59c246955f34
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (304165704852586547165172514849538293557478208439346494355457907203859389567702363854027706448846162232509865407397662555390958056265065993919275829518078533835175808693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (304165704852586547165172514849538293557478208439346494355457907203859389567702363854027706448846162232509865407397662555390958056265065993919275829518078533835175808693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P08AtanShifted.hi) = q11EdgeS003G002082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (304165704852786382263960906123879014000844494005660922313430829509886735222456093459189748514982785147014641128154417416743460458204216780996756389799245702319223288139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (304165704852786382263960906123879014000844494005660922313430829509886735222456093459189748514982785147014641128154417416743460458204216780996756389799245702319223288139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P08AtanShifted.lo) = q11EdgeS003G002082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082P08AtanValue_exact : atanI q11EdgeS003G002082P08AtanArgument = q11EdgeS003G002082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082P08AtanArgument q11EdgeS003G002082P08AtanMagnitude q11EdgeS003G002082P08AtanPositive q11EdgeS003G002082P08AtanValue
    q11EdgeS003G002082P08AtanMagnitude_exact q11EdgeS003G002082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P08AtanArgument = N3.frac (5719831084262549492159) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (0 : Int) * 1078976769550000000000 ≤ (5719831084262549492159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5719831084262549492159 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P08AtanPositive.lo = N3.frac (304165704852586547165172514849538293557478208439346494355457907203859389567702363854027706448846162232509865407397662555390958056265065993919275829518078533835175808693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9e638f9116bb39bc
  have hBridge10 : q11EdgeS003G002082P08AtanPositive.hi = N3.frac (304165704852786382263960906123879014000844494005660922313430829509886735222456093459189748514982785147014641128154417416743460458204216780996756389799245702319223288139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e0eb59c246955f34
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1522108235280 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (304165704852586547165172514849538293557478208439346494355457907203859389567702363854027706448846162232509865407397662555390958056265065993919275829518078533835175808693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35071644147250037014420227174919519923965694843754036316276681396395999276382587773825655129494580852134247039592363421574101162653651496241690516917645503177601056768 rfl
  have hInt13 : (304165704852586547165172514849538293557478208439346494355457907203859389567702363854027706448846162232509865407397662555390958056265065993919275829518078533835175808693 : Int) * 1099511627776 < ((1522108235280 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 184645798741787259958367346600132317954855560369282878512552576800986610059767947161048076765028850149263259385976013653934420813086256021917436011082354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G002082P08AtanPositive.lo) = N3.frac (1522108235280) 1099511627776 := root129_rdn_cert (1522108235280 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1522108235282 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (304165704852786382263960906123879014000844494005660922313430829509886735222456093459189748514982785147014641128154417416743460458204216780996756389799245702319223288139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35075216013814595464393169326092746062375116735808643519153860025887140518910697225016431569618383505799908767115095233131079989585980645825169645981535917718963748863 rfl
  have hInt17 : (304165704852786382263960906123879014000844494005660922313430829509886735222456093459189748514982785147014641128154417416743460458204216780996756389799245702319223288139 : Int) * 1099511627776 ≤ (1522108235282 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 184642226875222701508394404448959091816446138477228271309675398171495468817239837709857300324905047495597597658453281842377441986153926872333956882018464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G002082P08AtanPositive.hi) = N3.frac (1522108235282) 1099511627776 := root129_rup_cert (1522108235282 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082P08AtanValue.lo = N3.frac (95131764705) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G002082P08AtanValue.hi = N3.frac (761054117641) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1522108235280 : Int) * 68719476736 = (95131764705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082P08AtanPositive.lo) = q11EdgeS003G002082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1522108235282 : Int) * 549755813888 = (761054117641 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082P08AtanPositive.hi) = q11EdgeS003G002082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082P08 : EV := ⟨⟨((-742698701325 : Rat) / 1099511627776), ((-371349350649 : Rat) / 549755813888)⟩, ⟨((314775733155 : Rat) / 2199023255552), ((19673483325 : Rat) / 137438953472)⟩, ⟨((95131764705 : Rat) / 68719476736), ((761054117641 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G002082P08AtU_exact : edge q11EdgeS003G002082P08U q11EdgeS003G002082Y = q11EdgeS003G002082P08 := by
  refine q11Edge082_exact q11EdgeS003G002082P08U q11EdgeS003G002082Y q11EdgeS003G002082P08LogArgument q11EdgeS003G002082P08AtanArgument q11EdgeS003G002082P08LogValue q11EdgeS003G002082P08AtanValue q11EdgeS003G002082P08
    q11EdgeS003G002082P08LogArgument_exact q11EdgeS003G002082P08AtanArgument_exact q11EdgeS003G002082P08LogValue_exact q11EdgeS003G002082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P08U = N3.frac (5719831084262549492159) (5044400025523104205000) := rfl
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
  have hInt18 : (0 : Int) * 5044400025523104205000 ≤ (5719831084262549492159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5719831084262549492159 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082P08LogValue.lo = N3.frac (314775733155) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G002082P08LogValue.hi = N3.frac (19673483325) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (314775733155 : Int) * (2199023255552 : Int) = (314775733155 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.lo) = N3.frac (314775733155) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (19673483325 : Int) * (137438953472 : Int) = (19673483325 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.hi) = N3.frac (19673483325) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082P08AtanValue.lo = N3.frac (95131764705) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G002082P08AtanValue.hi = N3.frac (761054117641) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((314775733155 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1884247522397 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1884247522397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5719831084262549492159 : Int) * (-1884247522397 : Int) * (11092752966432408500672040796160000 : Int) = (-10777577549051055018455186328385123 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10777577549051055018455186328385123) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (541638328439082446321876992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (95131764705 : Int) * (541638328439082446321876992 : Int) = (160382756504674388644921875 : Int) * 1008880005104620841 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082P08AtanValue.lo) = N3.frac (160382756504674388644921875) (541638328439082446321876992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (541638328439082446321876992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10777577549051055018455186328385123 : Int) * 541638328439082446321876992 + (160382756504674388644921875 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (-7492938695835323539007186328385123 : Int) * 11092752966432408500672040796160000 * 541638328439082446321876992 := rfl
  have hBridge57 : ((q11EdgeS003G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P08AtanValue.lo)) = N3.frac (-7492938695835323539007186328385123) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((19673483325 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-117765470147 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.hi) - (1 : Rat)) = N3.frac (-117765470147) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (693297060402025531292002549760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5719831084262549492159 : Int) * (-117765470147 : Int) * (693297060402025531292002549760000 : Int) = (-673598596799603913728960725077373 : Int) * 5044400025523104205000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.hi) - (1 : Rat))) = N3.frac (-673598596799603913728960725077373) (693297060402025531292002549760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (761054117641 : Int) * (4333106627512659570575015936 : Int) = (1283062052039081010361796875 : Int) * 1008880005104620841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082P08AtanValue.hi) = N3.frac (1283062052039081010361796875) (4333106627512659570575015936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (693297060402025531292002549760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (693297060402025531292002549760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-673598596799603913728960725077373 : Int) * 4333106627512659570575015936 + (1283062052039081010361796875 : Int) * 693297060402025531292002549760000) * (693297060402025531292002549760000 : Int) = (-468308668473350952071073225077373 : Int) * 693297060402025531292002549760000 * 4333106627512659570575015936 := rfl
  have hBridge77 : ((q11EdgeS003G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P08AtanValue.hi)) = N3.frac (-468308668473350952071073225077373) (693297060402025531292002549760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-742698701325 : Int) * 11092752966432408500672040796160000 ≤ (-7492938695835323539007186328385123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4715975427614618160991583760023552 rfl
  have hInt80 : (-7492938695835323539007186328385123 : Int) * 1099511627776 < ((-742698701325 : Int)+1) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6376777538817790339680457036136447 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P08AtanValue.lo))) = N3.frac (-742698701325) 1099511627776 := root129_rdn_cert (-742698701325 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (693297060402025531292002549760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-742698701298 : Int)-1) * 693297060402025531292002549760000 < (-468308668473350952071073225077373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253482730625699103636213362327551 rfl
  have hInt84 : (-468308668473350952071073225077373 : Int) * 1099511627776 ≤ (-742698701298 : Int) * 693297060402025531292002549760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439814329776326427655789187432448 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P08AtanValue.hi))) = N3.frac (-742698701298) 1099511627776 := root129_rup_cert (-742698701298 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082P08.g.lo = N3.frac (-742698701325) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-742698701325 : Int) * 1099511627776 = (-742698701325 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P08AtanValue.lo))) = q11EdgeS003G002082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082P08.g.hi = N3.frac (-371349350649) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-742698701298 : Int) * 549755813888 = (-371349350649 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P08AtanValue.hi))) = q11EdgeS003G002082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082P08.l.lo = N3.frac (314775733155) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (314775733155 : Int) * 2199023255552 = (314775733155 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.lo) = q11EdgeS003G002082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082P08.l.hi = N3.frac (19673483325) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (19673483325 : Int) * 137438953472 = (19673483325 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P08LogValue.hi) = q11EdgeS003G002082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082P08.a.lo = N3.frac (95131764705) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (95131764705 : Int) * 68719476736 = (95131764705 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G002082P08AtanValue.lo = q11EdgeS003G002082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082P08.a.hi = N3.frac (761054117641) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (761054117641 : Int) * 549755813888 = (761054117641 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G002082P08AtanValue.hi = q11EdgeS003G002082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082P08_exact : edge (q11EdgeS003G002082X - pinnedEdge 8) q11EdgeS003G002082Y = q11EdgeS003G002082P08 := by
  rw [q11EdgeS003G002082P08U_exact]
  exact q11EdgeS003G002082P08AtU_exact

end Li2Lean.P0.Q11Data
end
