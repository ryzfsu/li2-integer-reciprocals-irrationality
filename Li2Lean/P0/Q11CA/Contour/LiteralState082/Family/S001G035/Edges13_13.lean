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
def q11EdgeS001G035082F04U : Rat := ((34605094497568068168829 : Rat) / 5016804105376814605000)
def q11EdgeS001G035082F04LogArgument : Rat := ((1197953177230648555685855791112462733247231241 : Rat) / 25168323431725661139517896296541306025000000)
def q11EdgeS001G035082F04AtanArgument : Rat := ((34605094497568068168829 : Rat) / 663786144050000000000)
theorem q11EdgeS001G035082F04U_exact : q11EdgeS001G035082X + frequencyEdge 4 = q11EdgeS001G035082F04U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 2 + (9 : Int) * 5016804105376814605000) * (5016804105376814605000 : Int) = (34605094497568068168829 : Int) * 5016804105376814605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G035082X + frequencyEdge 4) = N3.frac (34605094497568068168829) (5016804105376814605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082F04U = N3.frac (34605094497568068168829) (5016804105376814605000) := rfl
  have hInt9 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34605094497568068168829 : Int) * 5016804105376814605000 = (34605094497568068168829 : Int) * 5016804105376814605000 := rfl
  have hBridge12 : (q11EdgeS001G035082X + frequencyEdge 4) = q11EdgeS001G035082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082F04LogArgument_exact : q11EdgeS001G035082F04U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082F04LogArgument := by
  have hBridge1 : q11EdgeS001G035082F04U = N3.frac (34605094497568068168829) (5016804105376814605000) := rfl
  have hInt2 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34605094497568068168829 : Int) * (34605094497568068168829 : Int) * (25168323431725661139517896296541306025000000 : Int) = (1197512565185615788335453291112462733247231241 : Int) * 5016804105376814605000 * 5016804105376814605000 := rfl
  have hBridge6 : (q11EdgeS001G035082F04U * q11EdgeS001G035082F04U) = N3.frac (1197512565185615788335453291112462733247231241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04U ^ 2) = (q11EdgeS001G035082F04U * q11EdgeS001G035082F04U) := pow_two q11EdgeS001G035082F04U
  have hBridge8 : (q11EdgeS001G035082F04U ^ 2) = N3.frac (1197512565185615788335453291112462733247231241) (25168323431725661139517896296541306025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1197512565185615788335453291112462733247231241 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 25168323431725661139517896296541306025000000) * (25168323431725661139517896296541306025000000 : Int) = (1197953177230648555685855791112462733247231241 : Int) * 25168323431725661139517896296541306025000000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082F04U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (1197953177230648555685855791112462733247231241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082F04LogArgument = N3.frac (1197953177230648555685855791112462733247231241) (25168323431725661139517896296541306025000000) := rfl
  have hInt23 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1197953177230648555685855791112462733247231241 : Int) * 25168323431725661139517896296541306025000000 = (1197953177230648555685855791112462733247231241 : Int) * 25168323431725661139517896296541306025000000 := rfl
  have hBridge26 : ((q11EdgeS001G035082F04U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082F04AtanArgument_exact : q11EdgeS001G035082F04U / q11EdgeS001G035082Y = q11EdgeS001G035082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G035082F04U = N3.frac (34605094497568068168829) (5016804105376814605000) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34605094497568068168829 : Int) * 1003360821075362921 * (663786144050000000000 : Int) = (34605094497568068168829 : Int) * 5016804105376814605000 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082F04U / q11EdgeS001G035082Y) = N3.frac (34605094497568068168829) (663786144050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082F04AtanArgument = N3.frac (34605094497568068168829) (663786144050000000000) := rfl
  have hInt10 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34605094497568068168829 : Int) * 663786144050000000000 = (34605094497568068168829 : Int) * 663786144050000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082F04U / q11EdgeS001G035082Y) = q11EdgeS001G035082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082F04LogK : Int := 6
def q11EdgeS001G035082F04LogDown : Rat := ((25553796483 : Rat) / 34359738368)
def q11EdgeS001G035082F04LogUp : Rat := ((817721487457 : Rat) / 1099511627776)
def q11EdgeS001G035082F04LogY : Rat := ((-8805941885 : Rat) / 59913534851)
theorem q11EdgeS001G035082F04LogK_exact : logRed q11EdgeS001G035082F04LogArgument = q11EdgeS001G035082F04LogK := by
  have hBridge1 : q11EdgeS001G035082F04LogArgument = N3.frac (1197953177230648555685855791112462733247231241) (25168323431725661139517896296541306025000000) := rfl
  have hInt2 : (25168323431725661139517896296541306025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4626866345109281734573433698180000923557639 : Int) * 1197953177230648555685855791112462733247231241 + (220227988319569351016321704325286446031926969 : Int) * 25168323431725661139517896296541306025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082F04LogArgument.num = (1197953177230648555685855791112462733247231241 : Int) ∧ q11EdgeS001G035082F04LogArgument.den = (25168323431725661139517896296541306025000000 : Nat) := N3.canonical hInt2 (-4626866345109281734573433698180000923557639) (220227988319569351016321704325286446031926969) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1197953177230648555685855791112462733247231241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1197953177230648555685855791112462733247231241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1197953177230648555685855791112462733247231241 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25168323431725661139517896296541306025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25168323431725661139517896296541306025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25168323431725661139517896296541306025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (805386349815221156464572681489321792800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197953177230648555685855791112462733247231241 : Int) * 1 * (805386349815221156464572681489321792800000000 : Int) = (1197953177230648555685855791112462733247231241 : Int) * 25168323431725661139517896296541306025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082F04LogArgument / pow2z (5 : Int)) = N3.frac (1197953177230648555685855791112462733247231241) (805386349815221156464572681489321792800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (805386349815221156464572681489321792800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805386349815221156464572681489321792799999999 rfl
  have hInt41 : (4 : Int) * 805386349815221156464572681489321792800000000 < (1197953177230648555685855791112462733247231241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372314132431061041199276647380101028541693722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G035082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G035082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1197953177230648555685855791112462733247231241 : Int) - (Nat.log2 25168323431725661139517896296541306025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G035082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G035082F04LogDown_exact : rdn (q11EdgeS001G035082F04LogArgument / pow2z q11EdgeS001G035082F04LogK) = q11EdgeS001G035082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G035082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G035082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F04LogArgument = N3.frac (1197953177230648555685855791112462733247231241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610772699630442312929145362978643585600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1197953177230648555685855791112462733247231241 : Int) * 1 * (1610772699630442312929145362978643585600000000 : Int) = (1197953177230648555685855791112462733247231241 : Int) * 25168323431725661139517896296541306025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F04LogArgument / pow2z q11EdgeS001G035082F04LogK) = N3.frac (1197953177230648555685855791112462733247231241) (1610772699630442312929145362978643585600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1610772699630442312929145362978643585600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817721487456 : Int) * 1610772699630442312929145362978643585600000000 ≤ (1197953177230648555685855791112462733247231241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 979423630716914435918666134696033803390550016 rfl
  have hInt18 : (1197953177230648555685855791112462733247231241 : Int) * 1099511627776 < ((817721487456 : Int)+1) * 1610772699630442312929145362978643585600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 631349068913527877010479228282609782209449983 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082F04LogArgument / pow2z q11EdgeS001G035082F04LogK)) = N3.frac (817721487456) 1099511627776 := root129_rdn_cert (817721487456 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082F04LogDown = N3.frac (25553796483) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817721487456 : Int) * 34359738368 = (25553796483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082F04LogArgument / pow2z q11EdgeS001G035082F04LogK)) = q11EdgeS001G035082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082F04LogUp_exact : rup (q11EdgeS001G035082F04LogArgument / pow2z q11EdgeS001G035082F04LogK) = q11EdgeS001G035082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G035082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G035082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F04LogArgument = N3.frac (1197953177230648555685855791112462733247231241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610772699630442312929145362978643585600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1197953177230648555685855791112462733247231241 : Int) * 1 * (1610772699630442312929145362978643585600000000 : Int) = (1197953177230648555685855791112462733247231241 : Int) * 25168323431725661139517896296541306025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F04LogArgument / pow2z q11EdgeS001G035082F04LogK) = N3.frac (1197953177230648555685855791112462733247231241) (1610772699630442312929145362978643585600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1610772699630442312929145362978643585600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817721487457 : Int)-1) * 1610772699630442312929145362978643585600000000 < (1197953177230648555685855791112462733247231241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 979423630716914435918666134696033803390550015 rfl
  have hInt18 : (1197953177230648555685855791112462733247231241 : Int) * 1099511627776 ≤ (817721487457 : Int) * 1610772699630442312929145362978643585600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 631349068913527877010479228282609782209449984 rfl
  have hBridge19 : (rup (q11EdgeS001G035082F04LogArgument / pow2z q11EdgeS001G035082F04LogK)) = N3.frac (817721487457) 1099511627776 := root129_rup_cert (817721487457 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082F04LogUp = N3.frac (817721487457) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817721487457 : Int) * 1099511627776 = (817721487457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082F04LogArgument / pow2z q11EdgeS001G035082F04LogK)) = q11EdgeS001G035082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082F04LogY_exact : logCoordinate q11EdgeS001G035082F04LogDown = q11EdgeS001G035082F04LogY := by
  have hBridge1 : q11EdgeS001G035082F04LogDown = N3.frac (25553796483) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((25553796483 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-8805941885 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082F04LogDown - (1 : Rat)) = N3.frac (-8805941885) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((25553796483 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (59913534851 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082F04LogDown + (1 : Rat)) = N3.frac (59913534851) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8805941885 : Int) * 34359738368 * (59913534851 : Int) = (-8805941885 : Int) * 34359738368 * (59913534851 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082F04LogDown - (1 : Rat)) / (q11EdgeS001G035082F04LogDown + (1 : Rat))) = N3.frac (-8805941885) (59913534851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082F04LogDown = ((q11EdgeS001G035082F04LogDown - (1 : Rat)) / (q11EdgeS001G035082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082F04LogDown = N3.frac (-8805941885) (59913534851) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt23 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8805941885 : Int) * 59913534851 = (-8805941885 : Int) * 59913534851 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082F04LogDown = q11EdgeS001G035082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082F04LogH0 : Rat := ((416044324848617540198417674611341994073434321572894003456182142100676537720303348325879854568380605160199784668 : Rat) / 413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693)
def q11EdgeS001G035082F04LogH1 : Rat := ((38859001891098383714041821953501314396225374043313765704784986132730839941815232195940391 : Rat) / 115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093)
def q11EdgeS001G035082F04LogH2 : Rat := ((32557108843742583203155033019888083070297352107007097642424215478368 : Rat) / 160270244403220603935179827204131574000755891554372182063553152722465)
def q11EdgeS001G035082F04LogH3 : Rat := ((1297472376215051949780947161255529962165418399 : Rat) / 8929620621701756122875518268622957333228909893)
def q11EdgeS001G035082F04LogH4 : Rat := ((40183849754099883693236 : Rat) / 355373534175857167627899)
def q11EdgeS001G035082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082F04LogP1 : Rat := ((77544612481997353225 : Rat) / 3589631658341991592201)
def q11EdgeS001G035082F04LogP2 : Rat := ((6013166924983139714040595915905417900625 : Rat) / 12885455442571076656386029247652175084024401)
def q11EdgeS001G035082F04LogP3 : Rat := ((466288698987381218009054432465620861469976290038786073265625 : Rat) / 46254038788808255103948002079114451371069521372113183856725296601)
def q11EdgeS001G035082F04LogP4 : Rat := ((36158176467711188197246023206867713575178827095130085604586283468522182375390625 : Rat) / 166034961962484580983983177791330817239041868828745736213587646835534328504449963408801)
def q11EdgeS001G035082F04LogP5 : Rat := ((2803871782244339971693694722911995004381539563650546293647045320566829398660168871201524625478515625 : Rat) / 596004355852143021239553379419828353764133734657447542685256612164032329297094646719003887521970043446361001)
def q11EdgeS001G035082F04LogP6 : Rat := ((217425150803344610125113956728090439625436142142255263659082926692979882644129541856119958041847603541866430351806640625 : Rat) / 2139436104276578634801872996517986952463675283206066272220300405323404157982572391765614322268760578621040125612615802071422153201)
theorem q11EdgeS001G035082F04LogH6_exact : hsum (q11EdgeS001G035082F04LogY ^ 2) 6 0 = q11EdgeS001G035082F04LogH6 := by
  have hBridge1 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt2 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge6 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge8 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082F04LogH5_exact : hsum (q11EdgeS001G035082F04LogY ^ 2) 5 1 = q11EdgeS001G035082F04LogH5 := by
  have hBridge1 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt2 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge6 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge8 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77544612481997353225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3589631658341991592201 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH6)) = q11EdgeS001G035082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F04LogY ^ 2) 5 0 q11EdgeS001G035082F04LogH6 q11EdgeS001G035082F04LogH5 q11EdgeS001G035082F04LogH6_exact hBridge32
theorem q11EdgeS001G035082F04LogH4_exact : hsum (q11EdgeS001G035082F04LogY ^ 2) 4 2 = q11EdgeS001G035082F04LogH4 := by
  have hBridge1 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt2 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge6 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge8 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F04LogH4 = N3.frac (40183849754099883693236) (355373534175857167627899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39485948241761907514211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77544612481997353225 : Int) * (1 : Int) * (39485948241761907514211 : Int) = (77544612481997353225 : Int) * 3589631658341991592201 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH5) = N3.frac (77544612481997353225) (39485948241761907514211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39485948241761907514211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355373534175857167627899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39485948241761907514211 + (77544612481997353225 : Int) * 9) * (355373534175857167627899 : Int) = (40183849754099883693236 : Int) * 9 * 39485948241761907514211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH5)) = N3.frac (40183849754099883693236) (355373534175857167627899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355373534175857167627899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355373534175857167627899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40183849754099883693236 : Int) * 355373534175857167627899 = (40183849754099883693236 : Int) * 355373534175857167627899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH5)) = q11EdgeS001G035082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F04LogY ^ 2) 4 1 q11EdgeS001G035082F04LogH5 q11EdgeS001G035082F04LogH4 q11EdgeS001G035082F04LogH5_exact hBridge32
theorem q11EdgeS001G035082F04LogH3_exact : hsum (q11EdgeS001G035082F04LogY ^ 2) 3 3 = q11EdgeS001G035082F04LogH3 := by
  have hBridge1 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt2 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge6 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge8 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F04LogH3 = N3.frac (1297472376215051949780947161255529962165418399) (8929620621701756122875518268622957333228909893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F04LogH4 = N3.frac (40183849754099883693236) (355373534175857167627899) := rfl
  have hInt19 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355373534175857167627899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1275660088814536588982216895517565333318415699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77544612481997353225 : Int) * (40183849754099883693236 : Int) * (1275660088814536588982216895517565333318415699 : Int) = (3116041057216480114104323676852089835286100 : Int) * 3589631658341991592201 * 355373534175857167627899 := rfl
  have hBridge23 : ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH4) = N3.frac (3116041057216480114104323676852089835286100) (1275660088814536588982216895517565333318415699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1275660088814536588982216895517565333318415699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8929620621701756122875518268622957333228909893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1275660088814536588982216895517565333318415699 + (3116041057216480114104323676852089835286100 : Int) * 7) * (8929620621701756122875518268622957333228909893 : Int) = (1297472376215051949780947161255529962165418399 : Int) * 7 * 1275660088814536588982216895517565333318415699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH4)) = N3.frac (1297472376215051949780947161255529962165418399) (8929620621701756122875518268622957333228909893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8929620621701756122875518268622957333228909893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8929620621701756122875518268622957333228909893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1297472376215051949780947161255529962165418399 : Int) * 8929620621701756122875518268622957333228909893 = (1297472376215051949780947161255529962165418399 : Int) * 8929620621701756122875518268622957333228909893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH4)) = q11EdgeS001G035082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F04LogY ^ 2) 3 2 q11EdgeS001G035082F04LogH4 q11EdgeS001G035082F04LogH3 q11EdgeS001G035082F04LogH4_exact hBridge32
theorem q11EdgeS001G035082F04LogH2_exact : hsum (q11EdgeS001G035082F04LogY ^ 2) 2 4 = q11EdgeS001G035082F04LogH2 := by
  have hBridge1 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt2 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge6 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge8 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F04LogH2 = N3.frac (32557108843742583203155033019888083070297352107007097642424215478368) (160270244403220603935179827204131574000755891554372182063553152722465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F04LogH3 = N3.frac (1297472376215051949780947161255529962165418399) (8929620621701756122875518268622957333228909893) := rfl
  have hInt19 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8929620621701756122875518268622957333228909893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32054048880644120787035965440826314800151178310874436412710630544493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77544612481997353225 : Int) * (1297472376215051949780947161255529962165418399 : Int) * (32054048880644120787035965440826314800151178310874436412710630544493 : Int) = (100611992619692483223813515812353654029234759226532245942716986775 : Int) * 3589631658341991592201 * 8929620621701756122875518268622957333228909893 := rfl
  have hBridge23 : ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH3) = N3.frac (100611992619692483223813515812353654029234759226532245942716986775) (32054048880644120787035965440826314800151178310874436412710630544493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32054048880644120787035965440826314800151178310874436412710630544493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160270244403220603935179827204131574000755891554372182063553152722465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32054048880644120787035965440826314800151178310874436412710630544493 + (100611992619692483223813515812353654029234759226532245942716986775 : Int) * 5) * (160270244403220603935179827204131574000755891554372182063553152722465 : Int) = (32557108843742583203155033019888083070297352107007097642424215478368 : Int) * 5 * 32054048880644120787035965440826314800151178310874436412710630544493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH3)) = N3.frac (32557108843742583203155033019888083070297352107007097642424215478368) (160270244403220603935179827204131574000755891554372182063553152722465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160270244403220603935179827204131574000755891554372182063553152722465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160270244403220603935179827204131574000755891554372182063553152722465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32557108843742583203155033019888083070297352107007097642424215478368 : Int) * 160270244403220603935179827204131574000755891554372182063553152722465 = (32557108843742583203155033019888083070297352107007097642424215478368 : Int) * 160270244403220603935179827204131574000755891554372182063553152722465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH3)) = q11EdgeS001G035082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F04LogY ^ 2) 2 3 q11EdgeS001G035082F04LogH3 q11EdgeS001G035082F04LogH2 q11EdgeS001G035082F04LogH3_exact hBridge32
theorem q11EdgeS001G035082F04LogH1_exact : hsum (q11EdgeS001G035082F04LogY ^ 2) 1 5 = q11EdgeS001G035082F04LogH1 := by
  have hBridge1 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt2 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge6 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge8 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F04LogH1 = N3.frac (38859001891098383714041821953501314396225374043313765704784986132730839941815232195940391) (115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F04LogH2 = N3.frac (32557108843742583203155033019888083070297352107007097642424215478368) (160270244403220603935179827204131574000755891554372182063553152722465) := rfl
  have hInt19 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160270244403220603935179827204131574000755891554372182063553152722465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77544612481997353225 : Int) * (32557108843742583203155033019888083070297352107007097642424215478368 : Int) * (115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 : Int) = (504925677764445506741707883703895614006702343873500639446239713722410057287290648507360 : Int) * 3589631658341991592201 * 160270244403220603935179827204131574000755891554372182063553152722465 := rfl
  have hBridge23 : ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH2) = N3.frac (504925677764445506741707883703895614006702343873500639446239713722410057287290648507360) (115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 + (504925677764445506741707883703895614006702343873500639446239713722410057287290648507360 : Int) * 3) * (115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 : Int) = (38859001891098383714041821953501314396225374043313765704784986132730839941815232195940391 : Int) * 3 * 115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH2)) = N3.frac (38859001891098383714041821953501314396225374043313765704784986132730839941815232195940391) (115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38859001891098383714041821953501314396225374043313765704784986132730839941815232195940391 : Int) * 115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 = (38859001891098383714041821953501314396225374043313765704784986132730839941815232195940391 : Int) * 115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH2)) = q11EdgeS001G035082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F04LogY ^ 2) 1 4 q11EdgeS001G035082F04LogH2 q11EdgeS001G035082F04LogH1 q11EdgeS001G035082F04LogH2_exact hBridge32
theorem q11EdgeS001G035082F04LogH0_exact : hsum (q11EdgeS001G035082F04LogY ^ 2) 0 6 = q11EdgeS001G035082F04LogH0 := by
  have hBridge1 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt2 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge6 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge8 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F04LogH0 = N3.frac (416044324848617540198417674611341994073434321572894003456182142100676537720303348325879854568380605160199784668) (413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F04LogH1 = N3.frac (38859001891098383714041821953501314396225374043313765704784986132730839941815232195940391) (115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093) := rfl
  have hInt19 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77544612481997353225 : Int) * (38859001891098383714041821953501314396225374043313765704784986132730839941815232195940391 : Int) * (413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 : Int) = (3013306243082426479407182673400944914889643455282856375299309871002133517416758149610160515655365051871610975 : Int) * 3589631658341991592201 * 115062228640001814621900342209392256346656015098320795196016239257025289653583824642299093 := rfl
  have hBridge23 : ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH1) = N3.frac (3013306243082426479407182673400944914889643455282856375299309871002133517416758149610160515655365051871610975) (413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 + (3013306243082426479407182673400944914889643455282856375299309871002133517416758149610160515655365051871610975 : Int) * 1) * (413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 : Int) = (416044324848617540198417674611341994073434321572894003456182142100676537720303348325879854568380605160199784668 : Int) * 1 * 413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH1)) = N3.frac (416044324848617540198417674611341994073434321572894003456182142100676537720303348325879854568380605160199784668) (413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (416044324848617540198417674611341994073434321572894003456182142100676537720303348325879854568380605160199784668 : Int) * 413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 = (416044324848617540198417674611341994073434321572894003456182142100676537720303348325879854568380605160199784668 : Int) * 413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082F04LogY ^ 2) * q11EdgeS001G035082F04LogH1)) = q11EdgeS001G035082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F04LogY ^ 2) 0 5 q11EdgeS001G035082F04LogH1 q11EdgeS001G035082F04LogH0 q11EdgeS001G035082F04LogH1_exact hBridge32
theorem q11EdgeS001G035082F04LogP0_exact : (q11EdgeS001G035082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082F04LogP0 := by
  have hBridge1 : q11EdgeS001G035082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082F04LogP1_exact : (q11EdgeS001G035082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082F04LogP1 := by
  have hBridge1 : q11EdgeS001G035082F04LogP1 = N3.frac (77544612481997353225) (3589631658341991592201) := rfl
  have hBridge2 : q11EdgeS001G035082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt4 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge8 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge10 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77544612481997353225 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 1 * 3589631658341991592201 := rfl
  have hBridge15 : (q11EdgeS001G035082F04LogP0 * (q11EdgeS001G035082F04LogY ^ 2)) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77544612481997353225 : Int) * 3589631658341991592201 = (77544612481997353225 : Int) * 3589631658341991592201 := rfl
  have hBridge19 : (q11EdgeS001G035082F04LogP0 * (q11EdgeS001G035082F04LogY ^ 2)) = q11EdgeS001G035082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F04LogY ^ 2) 0 q11EdgeS001G035082F04LogP0 q11EdgeS001G035082F04LogP1 q11EdgeS001G035082F04LogP0_exact hBridge19
theorem q11EdgeS001G035082F04LogP2_exact : (q11EdgeS001G035082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082F04LogP2 := by
  have hBridge1 : q11EdgeS001G035082F04LogP2 = N3.frac (6013166924983139714040595915905417900625) (12885455442571076656386029247652175084024401) := rfl
  have hBridge2 : q11EdgeS001G035082F04LogP1 = N3.frac (77544612481997353225) (3589631658341991592201) := rfl
  have hBridge3 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt4 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge8 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge10 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge9.trans hBridge8
  have hInt11 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12885455442571076656386029247652175084024401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77544612481997353225 : Int) * (77544612481997353225 : Int) * (12885455442571076656386029247652175084024401 : Int) = (6013166924983139714040595915905417900625 : Int) * 3589631658341991592201 * 3589631658341991592201 := rfl
  have hBridge15 : (q11EdgeS001G035082F04LogP1 * (q11EdgeS001G035082F04LogY ^ 2)) = N3.frac (6013166924983139714040595915905417900625) (12885455442571076656386029247652175084024401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12885455442571076656386029247652175084024401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12885455442571076656386029247652175084024401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6013166924983139714040595915905417900625 : Int) * 12885455442571076656386029247652175084024401 = (6013166924983139714040595915905417900625 : Int) * 12885455442571076656386029247652175084024401 := rfl
  have hBridge19 : (q11EdgeS001G035082F04LogP1 * (q11EdgeS001G035082F04LogY ^ 2)) = q11EdgeS001G035082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F04LogY ^ 2) 1 q11EdgeS001G035082F04LogP1 q11EdgeS001G035082F04LogP2 q11EdgeS001G035082F04LogP1_exact hBridge19
theorem q11EdgeS001G035082F04LogP3_exact : (q11EdgeS001G035082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082F04LogP3 := by
  have hBridge1 : q11EdgeS001G035082F04LogP3 = N3.frac (466288698987381218009054432465620861469976290038786073265625) (46254038788808255103948002079114451371069521372113183856725296601) := rfl
  have hBridge2 : q11EdgeS001G035082F04LogP2 = N3.frac (6013166924983139714040595915905417900625) (12885455442571076656386029247652175084024401) := rfl
  have hBridge3 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt4 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge8 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge10 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge9.trans hBridge8
  have hInt11 : (12885455442571076656386029247652175084024401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46254038788808255103948002079114451371069521372113183856725296601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6013166924983139714040595915905417900625 : Int) * (77544612481997353225 : Int) * (46254038788808255103948002079114451371069521372113183856725296601 : Int) = (466288698987381218009054432465620861469976290038786073265625 : Int) * 12885455442571076656386029247652175084024401 * 3589631658341991592201 := rfl
  have hBridge15 : (q11EdgeS001G035082F04LogP2 * (q11EdgeS001G035082F04LogY ^ 2)) = N3.frac (466288698987381218009054432465620861469976290038786073265625) (46254038788808255103948002079114451371069521372113183856725296601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46254038788808255103948002079114451371069521372113183856725296601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46254038788808255103948002079114451371069521372113183856725296601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (466288698987381218009054432465620861469976290038786073265625 : Int) * 46254038788808255103948002079114451371069521372113183856725296601 = (466288698987381218009054432465620861469976290038786073265625 : Int) * 46254038788808255103948002079114451371069521372113183856725296601 := rfl
  have hBridge19 : (q11EdgeS001G035082F04LogP2 * (q11EdgeS001G035082F04LogY ^ 2)) = q11EdgeS001G035082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F04LogY ^ 2) 2 q11EdgeS001G035082F04LogP2 q11EdgeS001G035082F04LogP3 q11EdgeS001G035082F04LogP2_exact hBridge19
theorem q11EdgeS001G035082F04LogP4_exact : (q11EdgeS001G035082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082F04LogP4 := by
  have hBridge1 : q11EdgeS001G035082F04LogP4 = N3.frac (36158176467711188197246023206867713575178827095130085604586283468522182375390625) (166034961962484580983983177791330817239041868828745736213587646835534328504449963408801) := rfl
  have hBridge2 : q11EdgeS001G035082F04LogP3 = N3.frac (466288698987381218009054432465620861469976290038786073265625) (46254038788808255103948002079114451371069521372113183856725296601) := rfl
  have hBridge3 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt4 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge8 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge10 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge9.trans hBridge8
  have hInt11 : (46254038788808255103948002079114451371069521372113183856725296601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166034961962484580983983177791330817239041868828745736213587646835534328504449963408801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (466288698987381218009054432465620861469976290038786073265625 : Int) * (77544612481997353225 : Int) * (166034961962484580983983177791330817239041868828745736213587646835534328504449963408801 : Int) = (36158176467711188197246023206867713575178827095130085604586283468522182375390625 : Int) * 46254038788808255103948002079114451371069521372113183856725296601 * 3589631658341991592201 := rfl
  have hBridge15 : (q11EdgeS001G035082F04LogP3 * (q11EdgeS001G035082F04LogY ^ 2)) = N3.frac (36158176467711188197246023206867713575178827095130085604586283468522182375390625) (166034961962484580983983177791330817239041868828745736213587646835534328504449963408801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166034961962484580983983177791330817239041868828745736213587646835534328504449963408801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166034961962484580983983177791330817239041868828745736213587646835534328504449963408801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36158176467711188197246023206867713575178827095130085604586283468522182375390625 : Int) * 166034961962484580983983177791330817239041868828745736213587646835534328504449963408801 = (36158176467711188197246023206867713575178827095130085604586283468522182375390625 : Int) * 166034961962484580983983177791330817239041868828745736213587646835534328504449963408801 := rfl
  have hBridge19 : (q11EdgeS001G035082F04LogP3 * (q11EdgeS001G035082F04LogY ^ 2)) = q11EdgeS001G035082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F04LogY ^ 2) 3 q11EdgeS001G035082F04LogP3 q11EdgeS001G035082F04LogP4 q11EdgeS001G035082F04LogP3_exact hBridge19
theorem q11EdgeS001G035082F04LogP5_exact : (q11EdgeS001G035082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082F04LogP5 := by
  have hBridge1 : q11EdgeS001G035082F04LogP5 = N3.frac (2803871782244339971693694722911995004381539563650546293647045320566829398660168871201524625478515625) (596004355852143021239553379419828353764133734657447542685256612164032329297094646719003887521970043446361001) := rfl
  have hBridge2 : q11EdgeS001G035082F04LogP4 = N3.frac (36158176467711188197246023206867713575178827095130085604586283468522182375390625) (166034961962484580983983177791330817239041868828745736213587646835534328504449963408801) := rfl
  have hBridge3 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt4 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge8 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge10 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge9.trans hBridge8
  have hInt11 : (166034961962484580983983177791330817239041868828745736213587646835534328504449963408801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596004355852143021239553379419828353764133734657447542685256612164032329297094646719003887521970043446361001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36158176467711188197246023206867713575178827095130085604586283468522182375390625 : Int) * (77544612481997353225 : Int) * (596004355852143021239553379419828353764133734657447542685256612164032329297094646719003887521970043446361001 : Int) = (2803871782244339971693694722911995004381539563650546293647045320566829398660168871201524625478515625 : Int) * 166034961962484580983983177791330817239041868828745736213587646835534328504449963408801 * 3589631658341991592201 := rfl
  have hBridge15 : (q11EdgeS001G035082F04LogP4 * (q11EdgeS001G035082F04LogY ^ 2)) = N3.frac (2803871782244339971693694722911995004381539563650546293647045320566829398660168871201524625478515625) (596004355852143021239553379419828353764133734657447542685256612164032329297094646719003887521970043446361001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (596004355852143021239553379419828353764133734657447542685256612164032329297094646719003887521970043446361001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596004355852143021239553379419828353764133734657447542685256612164032329297094646719003887521970043446361001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2803871782244339971693694722911995004381539563650546293647045320566829398660168871201524625478515625 : Int) * 596004355852143021239553379419828353764133734657447542685256612164032329297094646719003887521970043446361001 = (2803871782244339971693694722911995004381539563650546293647045320566829398660168871201524625478515625 : Int) * 596004355852143021239553379419828353764133734657447542685256612164032329297094646719003887521970043446361001 := rfl
  have hBridge19 : (q11EdgeS001G035082F04LogP4 * (q11EdgeS001G035082F04LogY ^ 2)) = q11EdgeS001G035082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F04LogY ^ 2) 4 q11EdgeS001G035082F04LogP4 q11EdgeS001G035082F04LogP5 q11EdgeS001G035082F04LogP4_exact hBridge19
theorem q11EdgeS001G035082F04LogP6_exact : (q11EdgeS001G035082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082F04LogP6 := by
  have hBridge1 : q11EdgeS001G035082F04LogP6 = N3.frac (217425150803344610125113956728090439625436142142255263659082926692979882644129541856119958041847603541866430351806640625) (2139436104276578634801872996517986952463675283206066272220300405323404157982572391765614322268760578621040125612615802071422153201) := rfl
  have hBridge2 : q11EdgeS001G035082F04LogP5 = N3.frac (2803871782244339971693694722911995004381539563650546293647045320566829398660168871201524625478515625) (596004355852143021239553379419828353764133734657447542685256612164032329297094646719003887521970043446361001) := rfl
  have hBridge3 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hInt4 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge8 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge10 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge9.trans hBridge8
  have hInt11 : (596004355852143021239553379419828353764133734657447542685256612164032329297094646719003887521970043446361001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2139436104276578634801872996517986952463675283206066272220300405323404157982572391765614322268760578621040125612615802071422153201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2803871782244339971693694722911995004381539563650546293647045320566829398660168871201524625478515625 : Int) * (77544612481997353225 : Int) * (2139436104276578634801872996517986952463675283206066272220300405323404157982572391765614322268760578621040125612615802071422153201 : Int) = (217425150803344610125113956728090439625436142142255263659082926692979882644129541856119958041847603541866430351806640625 : Int) * 596004355852143021239553379419828353764133734657447542685256612164032329297094646719003887521970043446361001 * 3589631658341991592201 := rfl
  have hBridge15 : (q11EdgeS001G035082F04LogP5 * (q11EdgeS001G035082F04LogY ^ 2)) = N3.frac (217425150803344610125113956728090439625436142142255263659082926692979882644129541856119958041847603541866430351806640625) (2139436104276578634801872996517986952463675283206066272220300405323404157982572391765614322268760578621040125612615802071422153201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2139436104276578634801872996517986952463675283206066272220300405323404157982572391765614322268760578621040125612615802071422153201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2139436104276578634801872996517986952463675283206066272220300405323404157982572391765614322268760578621040125612615802071422153201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217425150803344610125113956728090439625436142142255263659082926692979882644129541856119958041847603541866430351806640625 : Int) * 2139436104276578634801872996517986952463675283206066272220300405323404157982572391765614322268760578621040125612615802071422153201 = (217425150803344610125113956728090439625436142142255263659082926692979882644129541856119958041847603541866430351806640625 : Int) * 2139436104276578634801872996517986952463675283206066272220300405323404157982572391765614322268760578621040125612615802071422153201 := rfl
  have hBridge19 : (q11EdgeS001G035082F04LogP5 * (q11EdgeS001G035082F04LogY ^ 2)) = q11EdgeS001G035082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F04LogY ^ 2) 5 q11EdgeS001G035082F04LogP5 q11EdgeS001G035082F04LogP6 q11EdgeS001G035082F04LogP5_exact hBridge19
def q11EdgeS001G035082F04LogPositive : QI := ⟨((4247175370119 : Rat) / 1099511627776), ((1061793842547 : Rat) / 274877906944)⟩
theorem q11EdgeS001G035082F04LogPositive_exact : logPos q11EdgeS001G035082F04LogArgument q11EdgeS001G035082F04LogK = q11EdgeS001G035082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082F04LogArgument q11EdgeS001G035082F04LogK q11EdgeS001G035082F04LogDown q11EdgeS001G035082F04LogUp q11EdgeS001G035082F04LogY q11EdgeS001G035082F04LogH0 q11EdgeS001G035082F04LogP6 q11EdgeS001G035082F04LogPositive
    q11EdgeS001G035082F04LogDown_exact q11EdgeS001G035082F04LogUp_exact q11EdgeS001G035082F04LogY_exact q11EdgeS001G035082F04LogH0_exact q11EdgeS001G035082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F04LogDown = N3.frac (25553796483) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G035082F04LogUp = N3.frac (817721487457) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082F04LogY = N3.frac (-8805941885) (59913534851) := rfl
  have hBridge7 : q11EdgeS001G035082F04LogH0 = N3.frac (416044324848617540198417674611341994073434321572894003456182142100676537720303348325879854568380605160199784668) (413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693) := rfl
  have hBridge8 : q11EdgeS001G035082F04LogP6 = N3.frac (217425150803344610125113956728090439625436142142255263659082926692979882644129541856119958041847603541866430351806640625) (2139436104276578634801872996517986952463675283206066272220300405323404157982572391765614322268760578621040125612615802071422153201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (25553796483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25553796482 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (59913534851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59913534850 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8805941885 : Int) * 1 < (0 : Int) * 59913534851 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8805941884 rfl
  have hBridge16 : q11EdgeS001G035082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G035082F04LogY) = N3.frac (8805941885) (59913534851) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8805941885) (59913534851))
  have hInt18 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8805941885 : Int) * (416044324848617540198417674611341994073434321572894003456182142100676537720303348325879854568380605160199784668 : Int) * (24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743 : Int) = (-3663662146200987481578917411584317561670677058135306385700129087313369410348001669928610040821411367601850418775922019180 : Int) * 59913534851 * 413031018605535113719010491937941049158544678117611147080882832229674404202886590176269694052725240108328173693 := rfl
  have hBridge22 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogH0) = N3.frac (-3663662146200987481578917411584317561670677058135306385700129087313369410348001669928610040821411367601850418775922019180) (24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3663662146200987481578917411584317561670677058135306385700129087313369410348001669928610040821411367601850418775922019180 : Int) * (24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743 : Int) = (-7327324292401974963157834823168635123341354116270612771400258174626738820696003339857220081642822735203700837551844038360 : Int) * 1 * 24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogH0)) = N3.frac (-7327324292401974963157834823168635123341354116270612771400258174626738820696003339857220081642822735203700837551844038360) (24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2139436104276578634801872996517986952463675283206066272220300405323404157982572391765614322268760578621040125612615802071422153201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128181179595062464179244019256956212924795689391913946615286621484033200945247160844679559120674132315786613087760874582679469166941574708051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8805941885 : Int) * (217425150803344610125113956728090439625436142142255263659082926692979882644129541856119958041847603541866430351806640625 : Int) * (128181179595062464179244019256956212924795689391913946615286621484033200945247160844679559120674132315786613087760874582679469166941574708051 : Int) = (1914633242311613700389736081949969158365691835483299254617236704854096084038324881996667382105148394816195950110409382100830078125 : Int) * 59913534851 * 2139436104276578634801872996517986952463675283206066272220300405323404157982572391765614322268760578621040125612615802071422153201 := rfl
  have hBridge32 : ((-q11EdgeS001G035082F04LogY) * q11EdgeS001G035082F04LogP6) = N3.frac (1914633242311613700389736081949969158365691835483299254617236704854096084038324881996667382105148394816195950110409382100830078125) (128181179595062464179244019256956212924795689391913946615286621484033200945247160844679559120674132315786613087760874582679469166941574708051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (59913534851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8805941885 : Int) * (-8805941885 : Int) * (3589631658341991592201 : Int) = (77544612481997353225 : Int) * 59913534851 * 59913534851 := rfl
  have hBridge37 : (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) = N3.frac (77544612481997353225) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G035082F04LogY ^ 2) = (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogY) := pow_two q11EdgeS001G035082F04LogY
  have hBridge39 : (q11EdgeS001G035082F04LogY ^ 2) = N3.frac (77544612481997353225) (3589631658341991592201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3589631658341991592201 - (77544612481997353225 : Int) * 1) * (3589631658341991592201 : Int) = (3512087045859994238976 : Int) * 1 * 3589631658341991592201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G035082F04LogY ^ 2)) = N3.frac (3512087045859994238976) (3589631658341991592201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (128181179595062464179244019256956212924795689391913946615286621484033200945247160844679559120674132315786613087760874582679469166941574708051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3589631658341991592201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (125412160139797384770842999761560002191141551050097752369405473733951950286404761855144829522251462098535424521703980896453531494042174488576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3512087045859994238976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1914633242311613700389736081949969158365691835483299254617236704854096084038324881996667382105148394816195950110409382100830078125 : Int) * 3589631658341991592201 * (125412160139797384770842999761560002191141551050097752369405473733951950286404761855144829522251462098535424521703980896453531494042174488576 : Int) = (1914633242311613700389736081949969158365691835483299254617236704854096084038324881996667382105148394816195950110409382100830078125 : Int) * 128181179595062464179244019256956212924795689391913946615286621484033200945247160844679559120674132315786613087760874582679469166941574708051 * (3512087045859994238976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G035082F04LogY) * q11EdgeS001G035082F04LogP6) / ((1 : Rat) - (q11EdgeS001G035082F04LogY ^ 2))) = N3.frac (1914633242311613700389736081949969158365691835483299254617236704854096084038324881996667382105148394816195950110409382100830078125) (125412160139797384770842999761560002191141551050097752369405473733951950286404761855144829522251462098535424521703980896453531494042174488576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (125412160139797384770842999761560002191141551050097752369405473733951950286404761855144829522251462098535424521703980896453531494042174488576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (62706080069898692385421499880780001095570775525048876184702736866975975143202380927572414761125731049267712260851990448226765747021087244288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1914633242311613700389736081949969158365691835483299254617236704854096084038324881996667382105148394816195950110409382100830078125 : Int) * (62706080069898692385421499880780001095570775525048876184702736866975975143202380927572414761125731049267712260851990448226765747021087244288 : Int) = (1914633242311613700389736081949969158365691835483299254617236704854096084038324881996667382105148394816195950110409382100830078125 : Int) * 1 * 125412160139797384770842999761560002191141551050097752369405473733951950286404761855144829522251462098535424521703980896453531494042174488576 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G035082F04LogY) * q11EdgeS001G035082F04LogP6) / ((1 : Rat) - (q11EdgeS001G035082F04LogY ^ 2)))) = N3.frac (1914633242311613700389736081949969158365691835483299254617236704854096084038324881996667382105148394816195950110409382100830078125) (62706080069898692385421499880780001095570775525048876184702736866975975143202380927572414761125731049267712260851990448226765747021087244288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G035082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G035082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G035082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G035082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817721487457 : Int) * 34359738368 - (25553796483 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS001G035082F04LogUp - q11EdgeS001G035082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817721487456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (25553796483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (817721487456 : Int) = (1 : Int) * 1099511627776 * (25553796483 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G035082F04LogUp - q11EdgeS001G035082F04LogDown) / q11EdgeS001G035082F04LogDown) = N3.frac (1) (817721487456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (62706080069898692385421499880780001095570775525048876184702736866975975143202380927572414761125731049267712260851990448226765747021087244288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7327324292401974963157834823168635123341354116270612771400258174626738820696003339857220081642822735203700837551844038360 : Int) * 62706080069898692385421499880780001095570775525048876184702736866975975143202380927572414761125731049267712260851990448226765747021087244288 - (1914633242311613700389736081949969158365691835483299254617236704854096084038324881996667382105148394816195950110409382100830078125 : Int) * 24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743) * (14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528 : Int) = (-4289033455135651092156579119826821878854104342302810573352952776879159747078472258438594699300707551624913791475117669327806394417766873233435 : Int) * 24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743 * 62706080069898692385421499880780001095570775525048876184702736866975975143202380927572414761125731049267712260851990448226765747021087244288 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082F04LogY) * q11EdgeS001G035082F04LogP6) / ((1 : Rat) - (q11EdgeS001G035082F04LogY ^ 2))))) = N3.frac (-4289033455135651092156579119826821878854104342302810573352952776879159747078472258438594699300707551624913791475117669327806394417766873233435) (14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G035082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6907036064217852564350302921514597059763359616416115950902143581519818429031252858290304093275091110411091581467060944338027423649726464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4289033455135651092156579119826821878854104342302810573352952776879159747078472258438594699300707551624913791475117669327806394417766873233435 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528) * (6907036064217852564350302921514597059763359616416115950902143581519818429031252858290304093275091110411091581467060944338027423649726464000000000000000000000 : Int) = (26680384919445780848770177624009460992058771208774540601066191618685288181397833225393550153943944554665337351056019701604789624347951423202407377768088384553 : Int) * 14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082F04LogY) * q11EdgeS001G035082F04LogP6) / ((1 : Rat) - (q11EdgeS001G035082F04LogY ^ 2))))) + ((q11EdgeS001G035082F04LogK : Rat) * L2.lo)) = N3.frac (26680384919445780848770177624009460992058771208774540601066191618685288181397833225393550153943944554665337351056019701604789624347951423202407377768088384553) (6907036064217852564350302921514597059763359616416115950902143581519818429031252858290304093275091110411091581467060944338027423649726464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (62706080069898692385421499880780001095570775525048876184702736866975975143202380927572414761125731049267712260851990448226765747021087244288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7327324292401974963157834823168635123341354116270612771400258174626738820696003339857220081642822735203700837551844038360 : Int) * 62706080069898692385421499880780001095570775525048876184702736866975975143202380927572414761125731049267712260851990448226765747021087244288 + (1914633242311613700389736081949969158365691835483299254617236704854096084038324881996667382105148394816195950110409382100830078125 : Int) * 24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743) * (14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528 : Int) = (-4289033454251090534208613590246763808993218591137860945359668521245996389435879867612888603818247221092335233070035140376797259887183377139685 : Int) * 24746148327766757457308183329958485577943970796840072537496560484640183452592306595326488547803061104757663049900736874743 * 62706080069898692385421499880780001095570775525048876184702736866975975143202380927572414761125731049267712260851990448226765747021087244288 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F04LogY) * q11EdgeS001G035082F04LogP6) / ((1 : Rat) - (q11EdgeS001G035082F04LogY ^ 2))))) = N3.frac (-4289033454251090534208613590246763808993218591137860945359668521245996389435879867612888603818247221092335233070035140376797259887183377139685) (14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817721487456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4289033454251090534208613590246763808993218591137860945359668521245996389435879867612888603818247221092335233070035140376797259887183377139685 : Int) * 817721487456 + (1 : Int) * 14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528) * (14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528 : Int) = (-4289033454233376551246993038247580015060661245705368109777533992630860479270210617903501216610225158633113119721097841576012046399962971572197 : Int) * 14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528 * 817721487456 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F04LogY) * q11EdgeS001G035082F04LogP6) / ((1 : Rat) - (q11EdgeS001G035082F04LogY ^ 2))))) + ((q11EdgeS001G035082F04LogUp - q11EdgeS001G035082F04LogDown) / q11EdgeS001G035082F04LogDown)) = N3.frac (-4289033454233376551246993038247580015060661245705368109777533992630860479270210617903501216610225158633113119721097841576012046399962971572197) (14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G035082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6907036064217852564350302921514597059763359616416115950902143581519818429031252858290304093275091110411091581467060944338027423649726464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4289033454233376551246993038247580015060661245705368109777533992630860479270210617903501216610225158633113119721097841576012046399962971572197 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528) * (6907036064217852564350302921514597059763359616416115950902143581519818429031252858290304093275091110411091581467060944338027423649726464000000000000000000000 : Int) = (26680384919876018876817976118613629622391545035102915246820948488538316006848854245249393785802274753409832761313807449458106597658109561679008166516529712087 : Int) * 14485104496146597941032366472460180253076849146286290398666332216271450258079749994269227809820043872380841532256809793540382887561871153430528 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F04LogY) * q11EdgeS001G035082F04LogP6) / ((1 : Rat) - (q11EdgeS001G035082F04LogY ^ 2))))) + ((q11EdgeS001G035082F04LogUp - q11EdgeS001G035082F04LogDown) / q11EdgeS001G035082F04LogDown)) + ((q11EdgeS001G035082F04LogK : Rat) * L2.hi)) = N3.frac (26680384919876018876817976118613629622391545035102915246820948488538316006848854245249393785802274753409832761313807449458106597658109561679008166516529712087) (6907036064217852564350302921514597059763359616416115950902143581519818429031252858290304093275091110411091581467060944338027423649726464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6907036064217852564350302921514597059763359616416115950902143581519818429031252858290304093275091110411091581467060944338027423649726464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247175370119 : Int) * 6907036064217852564350302921514597059763359616416115950902143581519818429031252858290304093275091110411091581467060944338027423649726464000000000000000000000 ≤ (26680384919445780848770177624009460992058771208774540601066191618685288181397833225393550153943944554665337351056019701604789624347951423202407377768088384553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334119564793811645768779641319299811043138375658489989874420537897879664439683069706077814701904023606567399016758818952623383945661435662613527707284144128 rfl
  have hInt115 : (26680384919445780848770177624009460992058771208774540601066191618685288181397833225393550153943944554665337351056019701604789624347951423202407377768088384553 : Int) * 1099511627776 < ((4247175370119 : Int)+1) * 6907036064217852564350302921514597059763359616416115950902143581519818429031252858290304093275091110411091581467060944338027423649726464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6572916499424040918581523280195297248720221240757625961027723043621938764591569788584226278573187086804524182450302125385404039704065028337386472292715855871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082F04LogY) * q11EdgeS001G035082F04LogP6) / ((1 : Rat) - (q11EdgeS001G035082F04LogY ^ 2))))) + ((q11EdgeS001G035082F04LogK : Rat) * L2.lo))) = N3.frac (4247175370119) 1099511627776 := root129_rdn_cert (4247175370119 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6907036064217852564350302921514597059763359616416115950902143581519818429031252858290304093275091110411091581467060944338027423649726464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247175370188 : Int)-1) * 6907036064217852564350302921514597059763359616416115950902143581519818429031252858290304093275091110411091581467060944338027423649726464000000000000000000000 < (26680384919876018876817976118613629622391545035102915246820948488538316006848854245249393785802274753409832761313807449458106597658109561679008166516529712087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3707381747951103605419984510711258094693816709542699395749863238423949393204737236241728118853448567953474282166209609108280328145612007786843347445992128511 rfl
  have hInt119 : (26680384919876018876817976118613629622391545035102915246820948488538316006848854245249393785802274753409832761313807449458106597658109561679008166516529712087 : Int) * 1099511627776 ≤ (4247175370188 : Int) * 6907036064217852564350302921514597059763359616416115950902143581519818429031252858290304093275091110411091581467060944338027423649726464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3199654316266748958930318410803338965069542906873416555152280343095869035826515622048575974421642542457617299300851335229747095504114456213156652554007871488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F04LogY) * q11EdgeS001G035082F04LogP6) / ((1 : Rat) - (q11EdgeS001G035082F04LogY ^ 2))))) + ((q11EdgeS001G035082F04LogUp - q11EdgeS001G035082F04LogDown) / q11EdgeS001G035082F04LogDown)) + ((q11EdgeS001G035082F04LogK : Rat) * L2.hi))) = N3.frac (4247175370188) 1099511627776 := root129_rup_cert (4247175370188 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G035082F04LogPositive.lo = N3.frac (4247175370119) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G035082F04LogPositive.hi = N3.frac (1061793842547) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247175370119 : Int) * 1099511627776 = (4247175370119 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082F04LogY) * q11EdgeS001G035082F04LogP6) / ((1 : Rat) - (q11EdgeS001G035082F04LogY ^ 2))))) + ((q11EdgeS001G035082F04LogK : Rat) * L2.lo))) = q11EdgeS001G035082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247175370188 : Int) * 274877906944 = (1061793842547 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G035082F04LogY * q11EdgeS001G035082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F04LogY) * q11EdgeS001G035082F04LogP6) / ((1 : Rat) - (q11EdgeS001G035082F04LogY ^ 2))))) + ((q11EdgeS001G035082F04LogUp - q11EdgeS001G035082F04LogDown) / q11EdgeS001G035082F04LogDown)) + ((q11EdgeS001G035082F04LogK : Rat) * L2.hi))) = q11EdgeS001G035082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G035082F04LogValue : QI := ⟨((4247175370119 : Rat) / 1099511627776), ((1061793842547 : Rat) / 274877906944)⟩
theorem q11EdgeS001G035082F04LogValue_exact : logI q11EdgeS001G035082F04LogArgument = q11EdgeS001G035082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082F04LogArgument q11EdgeS001G035082F04LogK q11EdgeS001G035082F04LogPositive q11EdgeS001G035082F04LogValue q11EdgeS001G035082F04LogK_exact q11EdgeS001G035082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F04LogArgument = N3.frac (1197953177230648555685855791112462733247231241) (25168323431725661139517896296541306025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt7 : (0 : Int) * 25168323431725661139517896296541306025000000 < (1197953177230648555685855791112462733247231241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197953177230648555685855791112462733247231240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082F04LogPositive.lo = N3.frac (4247175370119) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G035082F04LogPositive.hi = N3.frac (1061793842547) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G035082F04LogValue.lo = N3.frac (4247175370119) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G035082F04LogValue.hi = N3.frac (1061793842547) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4247175370119 : Int) * 1099511627776 = (4247175370119 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G035082F04LogPositive.lo = q11EdgeS001G035082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1061793842547 : Int) * 274877906944 = (1061793842547 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G035082F04LogPositive.hi = q11EdgeS001G035082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082F04AtanMagnitude : Rat := ((34605094497568068168829 : Rat) / 663786144050000000000)
def q11EdgeS001G035082F04AtanReduced : Rat := ((663786144050000000000 : Rat) / 34605094497568068168829)
def q11EdgeS001G035082F04AtanRatio : Rat := ((663786144050000000000 : Rat) / 34605094497568068168829)
def q11EdgeS001G035082F04AtanDown : Rat := ((659079785 : Rat) / 34359738368)
def q11EdgeS001G035082F04AtanUp : Rat := ((21090553121 : Rat) / 1099511627776)
def q11EdgeS001G035082F04AtanIndex : Nat := 0
theorem q11EdgeS001G035082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082F04AtanArgument = q11EdgeS001G035082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082F04AtanArgument = N3.frac (34605094497568068168829) (663786144050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (0 : Int) * 663786144050000000000 ≤ (34605094497568068168829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34605094497568068168829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082F04AtanMagnitude = N3.frac (34605094497568068168829) (663786144050000000000) := rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34605094497568068168829 : Int) * 663786144050000000000 = (34605094497568068168829 : Int) * 663786144050000000000 := rfl
  have hBridge11 : q11EdgeS001G035082F04AtanArgument = q11EdgeS001G035082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082F04AtanMagnitude = q11EdgeS001G035082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G035082F04AtanMagnitude = N3.frac (34605094497568068168829) (663786144050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (1 : Int) * 663786144050000000000 < (34605094497568068168829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33941308353518068168828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34605094497568068168829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34605094497568068168829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 663786144050000000000 * (34605094497568068168829 : Int) = (663786144050000000000 : Int) * 1 * (34605094497568068168829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082F04AtanMagnitude) = N3.frac (663786144050000000000) (34605094497568068168829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082F04AtanReduced = N3.frac (663786144050000000000) (34605094497568068168829) := rfl
  have hInt14 : (34605094497568068168829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34605094497568068168829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (663786144050000000000 : Int) * 34605094497568068168829 = (663786144050000000000 : Int) * 34605094497568068168829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082F04AtanMagnitude) = q11EdgeS001G035082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082F04AtanIndex_exact : atIdx q11EdgeS001G035082F04AtanReduced = q11EdgeS001G035082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G035082F04AtanReduced = N3.frac (663786144050000000000) (34605094497568068168829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34605094497568068168829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34605094497568068168828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (663786144050000000000 : Int) * 8 < (1 : Int) * 34605094497568068168829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29294805345168068168828 rfl
  have hBridge13 : q11EdgeS001G035082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082F04AtanIndex]
theorem q11EdgeS001G035082F04AtanRatio_exact : (q11EdgeS001G035082F04AtanReduced - (q11EdgeS001G035082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082F04AtanReduced * ((q11EdgeS001G035082F04AtanIndex : Rat) / 4)) = q11EdgeS001G035082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G035082F04AtanReduced = N3.frac (663786144050000000000) (34605094497568068168829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34605094497568068168829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34605094497568068168829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((663786144050000000000 : Int) * 1 - (0 : Int) * 34605094497568068168829) * (34605094497568068168829 : Int) = (663786144050000000000 : Int) * 34605094497568068168829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082F04AtanReduced - ((q11EdgeS001G035082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (663786144050000000000) (34605094497568068168829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34605094497568068168829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663786144050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34605094497568068168829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082F04AtanReduced * ((q11EdgeS001G035082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082F04AtanReduced * ((q11EdgeS001G035082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34605094497568068168829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34605094497568068168829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663786144050000000000 : Int) * 1 * (34605094497568068168829 : Int) = (663786144050000000000 : Int) * 34605094497568068168829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082F04AtanReduced - ((q11EdgeS001G035082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082F04AtanReduced * ((q11EdgeS001G035082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663786144050000000000) (34605094497568068168829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082F04AtanRatio = N3.frac (663786144050000000000) (34605094497568068168829) := rfl
  have hInt35 : (34605094497568068168829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34605094497568068168829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663786144050000000000 : Int) * 34605094497568068168829 = (663786144050000000000 : Int) * 34605094497568068168829 := rfl
  have hBridge38 : ((q11EdgeS001G035082F04AtanReduced - ((q11EdgeS001G035082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082F04AtanReduced * ((q11EdgeS001G035082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082F04AtanDown_exact : rdn q11EdgeS001G035082F04AtanRatio = q11EdgeS001G035082F04AtanDown := by
  have hBridge1 : q11EdgeS001G035082F04AtanRatio = N3.frac (663786144050000000000) (34605094497568068168829) := rfl
  have hInt2 : 0 < (34605094497568068168829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21090553120 : Int) * 34605094497568068168829 ≤ (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15990864602330847303520 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 < ((21090553120 : Int)+1) * 34605094497568068168829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18614229895237220865308 rfl
  have hBridge5 : (rdn q11EdgeS001G035082F04AtanRatio) = N3.frac (21090553120) 1099511627776 := root129_rdn_cert (21090553120 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21090553120 : Int) * 34359738368 = (659079785 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082F04AtanRatio) = q11EdgeS001G035082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082F04AtanUp_exact : rup q11EdgeS001G035082F04AtanRatio = q11EdgeS001G035082F04AtanUp := by
  have hBridge1 : q11EdgeS001G035082F04AtanRatio = N3.frac (663786144050000000000) (34605094497568068168829) := rfl
  have hInt2 : 0 < (34605094497568068168829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21090553121 : Int)-1) * 34605094497568068168829 < (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15990864602330847303519 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 ≤ (21090553121 : Int) * 34605094497568068168829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18614229895237220865309 rfl
  have hBridge5 : (rup q11EdgeS001G035082F04AtanRatio) = N3.frac (21090553121) 1099511627776 := root129_rup_cert (21090553121 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082F04AtanUp = N3.frac (21090553121) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21090553121 : Int) * 1099511627776 = (21090553121 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082F04AtanRatio) = q11EdgeS001G035082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082F04AtanH0 : Rat := ((227028521469112345352809994063231076536988214006058323588813961134623759807576225093871133040142036398989351 : Rat) / (99 * 2 ^ 350))
def q11EdgeS001G035082F04AtanH1 : Rat := ((64093924430584008236727231032889643337948913230993823661542908806275579182200947594313 : Rat) / (99 * 2 ^ 280))
def q11EdgeS001G035082F04AtanH2 : Rat := ((162862149745696626232241499279241966752257645756776809131828369251 : Rat) / (495 * 2 ^ 210))
def q11EdgeS001G035082F04AtanH3 : Rat := ((137946384688320067556171447874021962785114399 : Rat) / (693 * 2 ^ 140))
def q11EdgeS001G035082F04AtanH4 : Rat := ((12982598352424563521639 : Rat) / (99 * 2 ^ 70))
def q11EdgeS001G035082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082F04AtanP1 : Rat := ((434386162995646225 : Rat) / (1 * 2 ^ 70))
def q11EdgeS001G035082F04AtanP2 : Rat := ((188691338602080129766388305356750625 : Rat) / (1 * 2 ^ 140))
def q11EdgeS001G035082F04AtanP3 : Rat := ((81964906565869851755041230915017592897447288047640625 : Rat) / (1 * 2 ^ 210))
def q11EdgeS001G035082F04AtanP4 : Rat := ((35604421263444854900167356190146666621091149229253288730152258437890625 : Rat) / (1 * 2 ^ 280))
def q11EdgeS001G035082F04AtanP5 : Rat := ((15466067938308409042989191290149132789579203383487502328386389711478563758441447744140625 : Rat) / (1 * 2 ^ 350))
def q11EdgeS001G035082F04AtanP6 : Rat := ((6718245908351774734880468161419761223933527501738803498670386507742079913914146761814843412019629150390625 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS001G035082F04AtanH6_exact : hsum (-q11EdgeS001G035082F04AtanDown ^ 2) 6 0 = q11EdgeS001G035082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge8 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (-434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082F04AtanH5_exact : hsum (-q11EdgeS001G035082F04AtanDown ^ 2) 5 1 = q11EdgeS001G035082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge8 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (-434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-434386162995646225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH6)) = q11EdgeS001G035082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F04AtanDown ^ 2) 5 0 q11EdgeS001G035082F04AtanH6 q11EdgeS001G035082F04AtanH5 q11EdgeS001G035082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e7bb5d10d6099861 : q11EdgeS001G035082F04AtanH4 = N3.frac (12982598352424563521639) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanH4_exact : hsum (-q11EdgeS001G035082F04AtanDown ^ 2) 4 2 = q11EdgeS001G035082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge8 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (-434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F04AtanH4 = N3.frac (12982598352424563521639) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e7bb5d10d6099861
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-434386162995646225 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-434386162995646225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH5) = N3.frac (-434386162995646225) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-434386162995646225 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12982598352424563521639 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH5)) = N3.frac (12982598352424563521639) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12982598352424563521639 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12982598352424563521639 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH5)) = q11EdgeS001G035082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F04AtanDown ^ 2) 4 1 q11EdgeS001G035082F04AtanH5 q11EdgeS001G035082F04AtanH4 q11EdgeS001G035082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f3b28dbe72a78549 : q11EdgeS001G035082F04AtanH3 = N3.frac (137946384688320067556171447874021962785114399) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanH3_exact : hsum (-q11EdgeS001G035082F04AtanDown ^ 2) 3 3 = q11EdgeS001G035082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge8 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (-434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F04AtanH3 = N3.frac (137946384688320067556171447874021962785114399) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_f3b28dbe72a78549
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F04AtanH4 = N3.frac (12982598352424563521639) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e7bb5d10d6099861
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-434386162995646225 : Int) * (12982598352424563521639 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-5639461084023304582972705427110576162775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH4) = N3.frac (-5639461084023304582972705427110576162775) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-5639461084023304582972705427110576162775 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137946384688320067556171447874021962785114399 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH4)) = N3.frac (137946384688320067556171447874021962785114399) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137946384688320067556171447874021962785114399 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137946384688320067556171447874021962785114399 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH4)) = q11EdgeS001G035082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F04AtanDown ^ 2) 3 2 q11EdgeS001G035082F04AtanH4 q11EdgeS001G035082F04AtanH3 q11EdgeS001G035082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_712b1f3ac4bcfea7 : q11EdgeS001G035082F04AtanH2 = N3.frac (162862149745696626232241499279241966752257645756776809131828369251) (((495 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanH2_exact : hsum (-q11EdgeS001G035082F04AtanDown ^ 2) 2 4 = q11EdgeS001G035082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge8 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (-434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F04AtanH2 = N3.frac (162862149745696626232241499279241966752257645756776809131828369251) (((495 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_712b1f3ac4bcfea7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F04AtanH3 = N3.frac (137946384688320067556171447874021962785114399) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_f3b28dbe72a78549
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-434386162995646225 : Int) * (137946384688320067556171447874021962785114399 : Int) * (((99 * 2 ^ 210 : Nat) : Int) : Int) = (-8560285820554388220089958787146648206640988189519467936784825 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH3) = N3.frac (-8560285820554388220089958787146648206640988189519467936784825) (((99 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 210 : Nat) : Int) + (-8560285820554388220089958787146648206640988189519467936784825 : Int) * 5) * (((495 * 2 ^ 210 : Nat) : Int) : Int) = (162862149745696626232241499279241966752257645756776809131828369251 : Int) * 5 * ((99 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH3)) = N3.frac (162862149745696626232241499279241966752257645756776809131828369251) (((495 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (162862149745696626232241499279241966752257645756776809131828369251 : Int) * ((495 * 2 ^ 210 : Nat) : Int) = (162862149745696626232241499279241966752257645756776809131828369251 : Int) * ((495 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH3)) = q11EdgeS001G035082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F04AtanDown ^ 2) 2 3 q11EdgeS001G035082F04AtanH3 q11EdgeS001G035082F04AtanH2 q11EdgeS001G035082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f03d4a08d04f1c77 : q11EdgeS001G035082F04AtanH1 = N3.frac (64093924430584008236727231032889643337948913230993823661542908806275579182200947594313) (((99 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanH1_exact : hsum (-q11EdgeS001G035082F04AtanDown ^ 2) 1 5 = q11EdgeS001G035082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge8 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (-434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F04AtanH1 = N3.frac (64093924430584008236727231032889643337948913230993823661542908806275579182200947594313) (((99 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_f03d4a08d04f1c77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F04AtanH2 = N3.frac (162862149745696626232241499279241966752257645756776809131828369251) (((495 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_712b1f3ac4bcfea7
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-434386162995646225 : Int) * (162862149745696626232241499279241966752257645756776809131828369251 : Int) * (((99 * 2 ^ 280 : Nat) : Int) : Int) = (-14149012865051103615011892286480581250512457726780539766900715108262229570932845495 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((495 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH2) = N3.frac (-14149012865051103615011892286480581250512457726780539766900715108262229570932845495) (((99 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 280 : Nat) : Int) + (-14149012865051103615011892286480581250512457726780539766900715108262229570932845495 : Int) * 3) * (((99 * 2 ^ 280 : Nat) : Int) : Int) = (64093924430584008236727231032889643337948913230993823661542908806275579182200947594313 : Int) * 3 * ((99 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH2)) = N3.frac (64093924430584008236727231032889643337948913230993823661542908806275579182200947594313) (((99 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (64093924430584008236727231032889643337948913230993823661542908806275579182200947594313 : Int) * ((99 * 2 ^ 280 : Nat) : Int) = (64093924430584008236727231032889643337948913230993823661542908806275579182200947594313 : Int) * ((99 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH2)) = q11EdgeS001G035082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F04AtanDown ^ 2) 1 4 q11EdgeS001G035082F04AtanH2 q11EdgeS001G035082F04AtanH1 q11EdgeS001G035082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a33da0db6de672b2 : q11EdgeS001G035082F04AtanH0 = N3.frac (227028521469112345352809994063231076536988214006058323588813961134623759807576225093871133040142036398989351) (((99 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanH0_exact : hsum (-q11EdgeS001G035082F04AtanDown ^ 2) 0 6 = q11EdgeS001G035082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge8 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (-434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F04AtanH0 = N3.frac (227028521469112345352809994063231076536988214006058323588813961134623759807576225093871133040142036398989351) (((99 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_a33da0db6de672b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F04AtanH1 = N3.frac (64093924430584008236727231032889643337948913230993823661542908806275579182200947594313) (((99 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_f03d4a08d04f1c77
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-434386162995646225 : Int) * (64093924430584008236727231032889643337948913230993823661542908806275579182200947594313 : Int) * (((99 * 2 ^ 350 : Nat) : Int) : Int) = (-27841513904734296661274571675530601871719921601507661207333964681604925183770905060703717760406569918425 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH1) = N3.frac (-27841513904734296661274571675530601871719921601507661207333964681604925183770905060703717760406569918425) (((99 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 350 : Nat) : Int) + (-27841513904734296661274571675530601871719921601507661207333964681604925183770905060703717760406569918425 : Int) * 1) * (((99 * 2 ^ 350 : Nat) : Int) : Int) = (227028521469112345352809994063231076536988214006058323588813961134623759807576225093871133040142036398989351 : Int) * 1 * ((99 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH1)) = N3.frac (227028521469112345352809994063231076536988214006058323588813961134623759807576225093871133040142036398989351) (((99 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (227028521469112345352809994063231076536988214006058323588813961134623759807576225093871133040142036398989351 : Int) * ((99 * 2 ^ 350 : Nat) : Int) = (227028521469112345352809994063231076536988214006058323588813961134623759807576225093871133040142036398989351 : Int) * ((99 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082F04AtanDown ^ 2)) * q11EdgeS001G035082F04AtanH1)) = q11EdgeS001G035082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F04AtanDown ^ 2) 0 5 q11EdgeS001G035082F04AtanH1 q11EdgeS001G035082F04AtanH0 q11EdgeS001G035082F04AtanH1_exact hBridge33
theorem q11EdgeS001G035082F04AtanP0_exact : (q11EdgeS001G035082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G035082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e4959ff222bc20e : q11EdgeS001G035082F04AtanP1 = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanP1_exact : (q11EdgeS001G035082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G035082F04AtanP1 = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_9e4959ff222bc20e
  have hBridge2 : q11EdgeS001G035082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge10 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (434386162995646225 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F04AtanP0 * (q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (434386162995646225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (434386162995646225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F04AtanP0 * (q11EdgeS001G035082F04AtanDown ^ 2)) = q11EdgeS001G035082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F04AtanDown ^ 2) 0 q11EdgeS001G035082F04AtanP0 q11EdgeS001G035082F04AtanP1 q11EdgeS001G035082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3baa0fa0581c1f18 : q11EdgeS001G035082F04AtanP2 = N3.frac (188691338602080129766388305356750625) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanP2_exact : (q11EdgeS001G035082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G035082F04AtanP2 = N3.frac (188691338602080129766388305356750625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3baa0fa0581c1f18
  have hBridge2 : q11EdgeS001G035082F04AtanP1 = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_9e4959ff222bc20e
  have hBridge3 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge10 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (434386162995646225 : Int) * (434386162995646225 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (188691338602080129766388305356750625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F04AtanP1 * (q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (188691338602080129766388305356750625) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188691338602080129766388305356750625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (188691338602080129766388305356750625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F04AtanP1 * (q11EdgeS001G035082F04AtanDown ^ 2)) = q11EdgeS001G035082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F04AtanDown ^ 2) 1 q11EdgeS001G035082F04AtanP1 q11EdgeS001G035082F04AtanP2 q11EdgeS001G035082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9933a9ce05aa8f9f : q11EdgeS001G035082F04AtanP3 = N3.frac (81964906565869851755041230915017592897447288047640625) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanP3_exact : (q11EdgeS001G035082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G035082F04AtanP3 = N3.frac (81964906565869851755041230915017592897447288047640625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_9933a9ce05aa8f9f
  have hBridge2 : q11EdgeS001G035082F04AtanP2 = N3.frac (188691338602080129766388305356750625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3baa0fa0581c1f18
  have hBridge3 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge10 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188691338602080129766388305356750625 : Int) * (434386162995646225 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (81964906565869851755041230915017592897447288047640625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F04AtanP2 * (q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (81964906565869851755041230915017592897447288047640625) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81964906565869851755041230915017592897447288047640625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (81964906565869851755041230915017592897447288047640625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F04AtanP2 * (q11EdgeS001G035082F04AtanDown ^ 2)) = q11EdgeS001G035082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F04AtanDown ^ 2) 2 q11EdgeS001G035082F04AtanP2 q11EdgeS001G035082F04AtanP3 q11EdgeS001G035082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_87141564a1cec4b3 : q11EdgeS001G035082F04AtanP4 = N3.frac (35604421263444854900167356190146666621091149229253288730152258437890625) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanP4_exact : (q11EdgeS001G035082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G035082F04AtanP4 = N3.frac (35604421263444854900167356190146666621091149229253288730152258437890625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_87141564a1cec4b3
  have hBridge2 : q11EdgeS001G035082F04AtanP3 = N3.frac (81964906565869851755041230915017592897447288047640625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_9933a9ce05aa8f9f
  have hBridge3 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge10 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81964906565869851755041230915017592897447288047640625 : Int) * (434386162995646225 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (35604421263444854900167356190146666621091149229253288730152258437890625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F04AtanP3 * (q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (35604421263444854900167356190146666621091149229253288730152258437890625) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35604421263444854900167356190146666621091149229253288730152258437890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (35604421263444854900167356190146666621091149229253288730152258437890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F04AtanP3 * (q11EdgeS001G035082F04AtanDown ^ 2)) = q11EdgeS001G035082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F04AtanDown ^ 2) 3 q11EdgeS001G035082F04AtanP3 q11EdgeS001G035082F04AtanP4 q11EdgeS001G035082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_083e4ac95c872380 : q11EdgeS001G035082F04AtanP5 = N3.frac (15466067938308409042989191290149132789579203383487502328386389711478563758441447744140625) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanP5_exact : (q11EdgeS001G035082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G035082F04AtanP5 = N3.frac (15466067938308409042989191290149132789579203383487502328386389711478563758441447744140625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_083e4ac95c872380
  have hBridge2 : q11EdgeS001G035082F04AtanP4 = N3.frac (35604421263444854900167356190146666621091149229253288730152258437890625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_87141564a1cec4b3
  have hBridge3 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge10 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35604421263444854900167356190146666621091149229253288730152258437890625 : Int) * (434386162995646225 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (15466067938308409042989191290149132789579203383487502328386389711478563758441447744140625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F04AtanP4 * (q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (15466067938308409042989191290149132789579203383487502328386389711478563758441447744140625) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15466067938308409042989191290149132789579203383487502328386389711478563758441447744140625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (15466067938308409042989191290149132789579203383487502328386389711478563758441447744140625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F04AtanP4 * (q11EdgeS001G035082F04AtanDown ^ 2)) = q11EdgeS001G035082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F04AtanDown ^ 2) 4 q11EdgeS001G035082F04AtanP4 q11EdgeS001G035082F04AtanP5 q11EdgeS001G035082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3dd2c248c07edc27 : q11EdgeS001G035082F04AtanP6 = N3.frac (6718245908351774734880468161419761223933527501738803498670386507742079913914146761814843412019629150390625) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanP6_exact : (q11EdgeS001G035082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G035082F04AtanP6 = N3.frac (6718245908351774734880468161419761223933527501738803498670386507742079913914146761814843412019629150390625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_3dd2c248c07edc27
  have hBridge2 : q11EdgeS001G035082F04AtanP5 = N3.frac (15466067938308409042989191290149132789579203383487502328386389711478563758441447744140625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_083e4ac95c872380
  have hBridge3 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (659079785 : Int) * (659079785 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (434386162995646225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F04AtanDown ^ 2) = (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanDown) := pow_two q11EdgeS001G035082F04AtanDown
  have hBridge10 : (q11EdgeS001G035082F04AtanDown ^ 2) = N3.frac (434386162995646225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15466067938308409042989191290149132789579203383487502328386389711478563758441447744140625 : Int) * (434386162995646225 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (6718245908351774734880468161419761223933527501738803498670386507742079913914146761814843412019629150390625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F04AtanP5 * (q11EdgeS001G035082F04AtanDown ^ 2)) = N3.frac (6718245908351774734880468161419761223933527501738803498670386507742079913914146761814843412019629150390625) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6718245908351774734880468161419761223933527501738803498670386507742079913914146761814843412019629150390625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (6718245908351774734880468161419761223933527501738803498670386507742079913914146761814843412019629150390625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F04AtanP5 * (q11EdgeS001G035082F04AtanDown ^ 2)) = q11EdgeS001G035082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F04AtanDown ^ 2) 5 q11EdgeS001G035082F04AtanP5 q11EdgeS001G035082F04AtanP6 q11EdgeS001G035082F04AtanP5_exact hBridge19
def q11EdgeS001G035082F04AtanSeries : QI := ⟨((176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465 : Rat) / (99 * 2 ^ 455)), ((176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247 : Rat) / (99 * 2 ^ 455))⟩
def q11EdgeS001G035082F04AtanShifted : QI := ⟨((176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465 : Rat) / (99 * 2 ^ 455)), ((176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247 : Rat) / (99 * 2 ^ 455))⟩
def q11EdgeS001G035082F04AtanPositive : QI := ⟨((1362912010639388383180521455801289090125937276871223513181764400750171259092221680378095199373316112495500572244609866947253281755817402159892551394044361 : Rat) / (9441375732421875 * 2 ^ 455)), ((1362912010640187266740952933494101358456704152999403768846080805483467530843205303171579234907590835925685513064799962607956607178081503742979399878006327 : Rat) / (9441375732421875 * 2 ^ 455))⟩
def q11EdgeS001G035082F04AtanValue : QI := ⟨((53313151849 : Rat) / 34359738368), ((853010429585 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_878019621445aef4 : q11EdgeS001G035082F04AtanSeries.lo = N3.frac (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465) (((99 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2f62781a146e873 : q11EdgeS001G035082F04AtanSeries.hi = N3.frac (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247) (((99 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanSeries_exact : atser q11EdgeS001G035082F04AtanRatio = q11EdgeS001G035082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082F04AtanRatio q11EdgeS001G035082F04AtanDown q11EdgeS001G035082F04AtanUp q11EdgeS001G035082F04AtanH0 q11EdgeS001G035082F04AtanP6 q11EdgeS001G035082F04AtanSeries
    q11EdgeS001G035082F04AtanDown_exact q11EdgeS001G035082F04AtanUp_exact q11EdgeS001G035082F04AtanH0_exact q11EdgeS001G035082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F04AtanDown = N3.frac (659079785) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G035082F04AtanUp = N3.frac (21090553121) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082F04AtanH0 = N3.frac (227028521469112345352809994063231076536988214006058323588813961134623759807576225093871133040142036398989351) (((99 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_a33da0db6de672b2
  have hBridge7 : q11EdgeS001G035082F04AtanP6 = N3.frac (6718245908351774734880468161419761223933527501738803498670386507742079913914146761814843412019629150390625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_3dd2c248c07edc27
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (659079785 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659079785 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (659079785 : Int) * (227028521469112345352809994063231076536988214006058323588813961134623759807576225093871133040142036398989351 : Int) * (((99 * 2 ^ 385 : Nat) : Int) : Int) = (149629909118730448715975760033045614329316736634646908608375933909606183669868979805980191181803209719308075674369535 : Int) * 34359738368 * ((99 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanH0) = N3.frac (149629909118730448715975760033045614329316736634646908608375933909606183669868979805980191181803209719308075674369535) (((99 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (659079785 : Int) * (6718245908351774734880468161419761223933527501738803498670386507742079913914146761814843412019629150390625 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (4427860068853617396633450956527881522221446160137597736060926125389550865115354356235373205802563596219185791015625 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanP6) = N3.frac (4427860068853617396633450956527881522221446160137597736060926125389550865115354356235373205802563596219185791015625) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4427860068853617396633450956527881522221446160137597736060926125389550865115354356235373205802563596219185791015625 : Int) * 1 * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (340604620681047492048726996655990886324726627702892133543148163491503912701181104325797938907889507401475830078125 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanP6) / (13 : Rat)) = N3.frac (340604620681047492048726996655990886324726627702892133543148163491503912701181104325797938907889507401475830078125) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : ((149629909118730448715975760033045614329316736634646908608375933909606183669868979805980191181803209719308075674369535 : Int) * ((1 * 2 ^ 455 : Nat) : Int) - (340604620681047492048726996655990886324726627702892133543148163491503912701181104325797938907889507401475830078125 : Int) * ((99 * 2 ^ 385 : Nat) : Int)) * (((99 * 2 ^ 455 : Nat) : Int) : Int) = (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465 : Int) * ((99 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanH0) - ((q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanP6) / (13 : Rat))) = N3.frac (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465) (((99 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt37 : ((149629909118730448715975760033045614329316736634646908608375933909606183669868979805980191181803209719308075674369535 : Int) * ((1 * 2 ^ 455 : Nat) : Int) + (340604620681047492048726996655990886324726627702892133543148163491503912701181104325797938907889507401475830078125 : Int) * ((99 * 2 ^ 385 : Nat) : Int)) * (((99 * 2 ^ 455 : Nat) : Int) : Int) = (176651816914280940925037536661036556233952383057722016664100807302244668971932788146206147000505566398708071970834034614488122000964522215 : Int) * ((99 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanH0) + ((q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanP6) / (13 : Rat))) = N3.frac (176651816914280940925037536661036556233952383057722016664100807302244668971932788146206147000505566398708071970834034614488122000964522215) (((99 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21090553121 : Int) * 34359738368 - (659079785 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS001G035082F04AtanUp - q11EdgeS001G035082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt47 : ((176651816914280940925037536661036556233952383057722016664100807302244668971932788146206147000505566398708071970834034614488122000964522215 : Int) * 1099511627776 + (1 : Int) * ((99 * 2 ^ 455 : Nat) : Int)) * (((99 * 2 ^ 455 : Nat) : Int) : Int) = (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247 : Int) * ((99 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanH0) + ((q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G035082F04AtanUp - q11EdgeS001G035082F04AtanDown)) = N3.frac (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247) (((99 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082F04AtanSeries.lo = N3.frac (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465) (((99 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_878019621445aef4
  have hBridge52 : q11EdgeS001G035082F04AtanSeries.hi = N3.frac (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247) (((99 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b2f62781a146e873
  have hInt53 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt54 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt55 : (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465 : Int) * ((99 * 2 ^ 455 : Nat) : Int) = (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465 : Int) * ((99 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanH0) - ((q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanP6) / (13 : Rat))) = q11EdgeS001G035082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt58 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt59 : (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247 : Int) * ((99 * 2 ^ 455 : Nat) : Int) = (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247 : Int) * ((99 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanH0) + ((q11EdgeS001G035082F04AtanDown * q11EdgeS001G035082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G035082F04AtanUp - q11EdgeS001G035082F04AtanDown)) = q11EdgeS001G035082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f2786a9219cb9b6d : q11EdgeS001G035082F04AtanShifted.lo = N3.frac (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465) (((99 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5aac329b6861c1ed : q11EdgeS001G035082F04AtanShifted.hi = N3.frac (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247) (((99 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanShifted_exact : atanS q11EdgeS001G035082F04AtanReduced = q11EdgeS001G035082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082F04AtanReduced q11EdgeS001G035082F04AtanRatio q11EdgeS001G035082F04AtanIndex q11EdgeS001G035082F04AtanSeries q11EdgeS001G035082F04AtanShifted
    q11EdgeS001G035082F04AtanIndex_exact q11EdgeS001G035082F04AtanRatio_exact q11EdgeS001G035082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F04AtanSeries.lo = N3.frac (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465) (((99 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_878019621445aef4
  have hBridge5 : q11EdgeS001G035082F04AtanSeries.hi = N3.frac (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247) (((99 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b2f62781a146e873
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt8 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt9 : ((0 : Int) * ((99 * 2 ^ 455 : Nat) : Int) + (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465 : Int) * 1) * (((99 * 2 ^ 455 : Nat) : Int) : Int) = (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465 : Int) * 1 * ((99 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082F04AtanSeries.lo) = N3.frac (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465) (((99 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : ((0 : Int) * ((99 * 2 ^ 455 : Nat) : Int) + (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247 : Int) * 1) * (((99 * 2 ^ 455 : Nat) : Int) : Int) = (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247 : Int) * 1 * ((99 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082F04AtanSeries.hi) = N3.frac (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247) (((99 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082F04AtanShifted.lo = N3.frac (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465) (((99 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f2786a9219cb9b6d
  have hBridge17 : q11EdgeS001G035082F04AtanShifted.hi = N3.frac (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247) (((99 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5aac329b6861c1ed
  have hInt18 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465 : Int) * ((99 * 2 ^ 455 : Nat) : Int) = (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465 : Int) * ((99 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082F04AtanSeries.lo) = q11EdgeS001G035082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247 : Int) * ((99 * 2 ^ 455 : Nat) : Int) = (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247 : Int) * ((99 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082F04AtanSeries.hi) = q11EdgeS001G035082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dec020ca1a19bebb : q11EdgeS001G035082F04AtanPositive.lo = N3.frac (1362912010639388383180521455801289090125937276871223513181764400750171259092221680378095199373316112495500572244609866947253281755817402159892551394044361) (((9441375732421875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f91504322348f755 : q11EdgeS001G035082F04AtanPositive.hi = N3.frac (1362912010640187266740952933494101358456704152999403768846080805483467530843205303171579234907590835925685513064799962607956607178081503742979399878006327) (((9441375732421875 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G035082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F04AtanPositive_exact : atanP q11EdgeS001G035082F04AtanMagnitude = q11EdgeS001G035082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082F04AtanMagnitude q11EdgeS001G035082F04AtanReduced q11EdgeS001G035082F04AtanShifted q11EdgeS001G035082F04AtanPositive
    q11EdgeS001G035082F04AtanReduced_exact q11EdgeS001G035082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F04AtanMagnitude = N3.frac (34605094497568068168829) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (1 : Int) * 663786144050000000000 < (34605094497568068168829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33941308353518068168828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082F04AtanShifted.lo = N3.frac (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465) (((99 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f2786a9219cb9b6d
  have hBridge24 : q11EdgeS001G035082F04AtanShifted.hi = N3.frac (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247) (((99 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5aac329b6861c1ed
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (((9441375732421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((99 * 2 ^ 455 : Nat) : Int) - (176651816922657842161547566906955227017343657674427560806624178913019738505650058332752684374802364073400144060422710453269217997396054247 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 455 : Nat) : Int) : Int) = (1362912010639388383180521455801289090125937276871223513181764400750171259092221680378095199373316112495500572244609866947253281755817402159892551394044361 : Int) * 100000000000000000000 * ((99 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082F04AtanShifted.hi) = N3.frac (1362912010639388383180521455801289090125937276871223513181764400750171259092221680378095199373316112495500572244609866947253281755817402159892551394044361) (((9441375732421875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((99 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt42 : (((9441375732421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((99 * 2 ^ 455 : Nat) : Int) - (176651816914280940924970096946141708830526735112384130468608511429959496329491244809834829225790732540051563978930272492022629786609053465 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 455 : Nat) : Int) : Int) = (1362912010640187266740952933494101358456704152999403768846080805483467530843205303171579234907590835925685513064799962607956607178081503742979399878006327 : Int) * 200000000000000000000 * ((99 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082F04AtanShifted.lo) = N3.frac (1362912010640187266740952933494101358456704152999403768846080805483467530843205303171579234907590835925685513064799962607956607178081503742979399878006327) (((9441375732421875 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082F04AtanPositive.lo = N3.frac (1362912010639388383180521455801289090125937276871223513181764400750171259092221680378095199373316112495500572244609866947253281755817402159892551394044361) (((9441375732421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dec020ca1a19bebb
  have hBridge46 : q11EdgeS001G035082F04AtanPositive.hi = N3.frac (1362912010640187266740952933494101358456704152999403768846080805483467530843205303171579234907590835925685513064799962607956607178081503742979399878006327) (((9441375732421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f91504322348f755
  have hInt47 : (((9441375732421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (1362912010639388383180521455801289090125937276871223513181764400750171259092221680378095199373316112495500572244609866947253281755817402159892551394044361 : Int) * ((9441375732421875 * 2 ^ 455 : Nat) : Int) = (1362912010639388383180521455801289090125937276871223513181764400750171259092221680378095199373316112495500572244609866947253281755817402159892551394044361 : Int) * ((9441375732421875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082F04AtanShifted.hi) = q11EdgeS001G035082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (1362912010640187266740952933494101358456704152999403768846080805483467530843205303171579234907590835925685513064799962607956607178081503742979399878006327 : Int) * ((9441375732421875 * 2 ^ 455 : Nat) : Int) = (1362912010640187266740952933494101358456704152999403768846080805483467530843205303171579234907590835925685513064799962607956607178081503742979399878006327 : Int) * ((9441375732421875 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082F04AtanShifted.lo) = q11EdgeS001G035082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082F04AtanValue_exact : atanI q11EdgeS001G035082F04AtanArgument = q11EdgeS001G035082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082F04AtanArgument q11EdgeS001G035082F04AtanMagnitude q11EdgeS001G035082F04AtanPositive q11EdgeS001G035082F04AtanValue
    q11EdgeS001G035082F04AtanMagnitude_exact q11EdgeS001G035082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F04AtanArgument = N3.frac (34605094497568068168829) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (0 : Int) * 663786144050000000000 ≤ (34605094497568068168829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34605094497568068168829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082F04AtanPositive.lo = N3.frac (1362912010639388383180521455801289090125937276871223513181764400750171259092221680378095199373316112495500572244609866947253281755817402159892551394044361) (((9441375732421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dec020ca1a19bebb
  have hBridge10 : q11EdgeS001G035082F04AtanPositive.hi = N3.frac (1362912010640187266740952933494101358456704152999403768846080805483467530843205303171579234907590835925685513064799962607956607178081503742979399878006327) (((9441375732421875 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f91504322348f755
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1706020859168 : Int) * ((9441375732421875 * 2 ^ 455 : Nat) : Int) ≤ (1362912010639388383180521455801289090125937276871223513181764400750171259092221680378095199373316112495500572244609866947253281755817402159892551394044361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 602906330623912711207323526477985258251578155591917424118318056041514913305193241274982192125497386611183476489399292104751290370219804523453355063771136 rfl
  have hInt13 : (1362912010639388383180521455801289090125937276871223513181764400750171259092221680378095199373316112495500572244609866947253281755817402159892551394044361 : Int) * 1099511627776 < ((1706020859168 : Int)+1) * ((9441375732421875 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 275475428473561436307118087058543658997085109887141266895689875097197117007628956104081699728294031730070059143173359450667722828423395476546644936228863 rfl
  have hBridge14 : (rdn q11EdgeS001G035082F04AtanPositive.lo) = N3.frac (1706020859168) 1099511627776 := root129_rdn_cert (1706020859168 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1706020859170 : Int)-1) * ((9441375732421875 * 2 ^ 455 : Nat) : Int) < (1362912010640187266740952933494101358456704152999403768846080805483467530843205303171579234907590835925685513064799962607956607178081503742979399878006327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 602906335459939066625931960485838695080944220329233139710925023898851709773579240455745298566556542199370546509894172599177160161615891902352421396938751 rfl
  have hInt17 : (1362912010640187266740952933494101358456704152999403768846080805483467530843205303171579234907590835925685513064799962607956607178081503742979399878006327 : Int) * 1099511627776 ≤ (1706020859170 : Int) * ((9441375732421875 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 275475423637535080888509653050690222167719045149825551303082907239860320539242956923318593287234876141882989122678478956241853037027308097647578603061248 rfl
  have hBridge18 : (rup q11EdgeS001G035082F04AtanPositive.hi) = N3.frac (1706020859170) 1099511627776 := root129_rup_cert (1706020859170 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082F04AtanValue.lo = N3.frac (53313151849) (34359738368) := rfl
  have hBridge20 : q11EdgeS001G035082F04AtanValue.hi = N3.frac (853010429585) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706020859168 : Int) * 34359738368 = (53313151849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082F04AtanPositive.lo) = q11EdgeS001G035082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706020859170 : Int) * 549755813888 = (853010429585 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082F04AtanPositive.hi) = q11EdgeS001G035082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082F04 : EV := ⟨⟨((7289637182279 : Rat) / 1099511627776), ((3644818591259 : Rat) / 549755813888)⟩, ⟨((4247175370119 : Rat) / 2199023255552), ((1061793842547 : Rat) / 549755813888)⟩, ⟨((53313151849 : Rat) / 34359738368), ((853010429585 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G035082F04AtU_exact : edge q11EdgeS001G035082F04U q11EdgeS001G035082Y = q11EdgeS001G035082F04 := by
  refine q11Edge082_exact q11EdgeS001G035082F04U q11EdgeS001G035082Y q11EdgeS001G035082F04LogArgument q11EdgeS001G035082F04AtanArgument q11EdgeS001G035082F04LogValue q11EdgeS001G035082F04AtanValue q11EdgeS001G035082F04
    q11EdgeS001G035082F04LogArgument_exact q11EdgeS001G035082F04AtanArgument_exact q11EdgeS001G035082F04LogValue_exact q11EdgeS001G035082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F04U = N3.frac (34605094497568068168829) (5016804105376814605000) := rfl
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
  have hInt18 : (0 : Int) * 5016804105376814605000 ≤ (34605094497568068168829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34605094497568068168829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082F04LogValue.lo = N3.frac (4247175370119) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G035082F04LogValue.hi = N3.frac (1061793842547) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4247175370119 : Int) * (2199023255552 : Int) = (4247175370119 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.lo) = N3.frac (4247175370119) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1061793842547 : Int) * (549755813888 : Int) = (1061793842547 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.hi) = N3.frac (1061793842547) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082F04AtanValue.lo = N3.frac (53313151849) (34359738368) := rfl
  have hBridge37 : q11EdgeS001G035082F04AtanValue.hi = N3.frac (853010429585) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4247175370119 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048152114567 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.lo) - (1 : Rat)) = N3.frac (2048152114567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34605094497568068168829 : Int) * (2048152114567 : Int) * (11032068896272361720386640936960000 : Int) = (70876497469984895259004319906232043 : Int) * 5016804105376814605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.lo) - (1 : Rat))) = N3.frac (70876497469984895259004319906232043) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269337619537899456064126976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (53313151849 : Int) * (269337619537899456064126976 : Int) = (55294580457812246638203125 : Int) * 1003360821075362921 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082F04AtanValue.lo) = N3.frac (55294580457812246638203125) (269337619537899456064126976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269337619537899456064126976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70876497469984895259004319906232043 : Int) * 269337619537899456064126976 + (55294580457812246638203125 : Int) * 11032068896272361720386640936960000) * (11032068896272361720386640936960000 : Int) = (73141363485536884881305119906232043 : Int) * 11032068896272361720386640936960000 * 269337619537899456064126976 := rfl
  have hBridge57 : ((q11EdgeS001G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F04AtanValue.lo)) = N3.frac (73141363485536884881305119906232043) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1061793842547 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512038028659 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.hi) - (1 : Rat)) = N3.frac (512038028659) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34605094497568068168829 : Int) * (512038028659 : Int) * (2758017224068090430096660234240000 : Int) = (17719124368093161694834129152470311 : Int) * 5016804105376814605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.hi) - (1 : Rat))) = N3.frac (17719124368093161694834129152470311) (2758017224068090430096660234240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (853010429585 : Int) * (4309401912606391297026031616 : Int) = (884713287326033112061328125 : Int) * 1003360821075362921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082F04AtanValue.hi) = N3.frac (884713287326033112061328125) (4309401912606391297026031616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2758017224068090430096660234240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17719124368093161694834129152470311 : Int) * 4309401912606391297026031616 + (884713287326033112061328125 : Int) * 2758017224068090430096660234240000) * (2758017224068090430096660234240000 : Int) = (18285340871981822886553379152470311 : Int) * 2758017224068090430096660234240000 * 4309401912606391297026031616 := rfl
  have hBridge77 : ((q11EdgeS001G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F04AtanValue.hi)) = N3.frac (18285340871981822886553379152470311) (2758017224068090430096660234240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11032068896272361720386640936960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7289637182279 : Int) * 11032068896272361720386640936960000 ≤ (73141363485536884881305119906232043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8092911188182829289247217568186368 rfl
  have hInt80 : (73141363485536884881305119906232043 : Int) * 1099511627776 < ((7289637182279 : Int)+1) * 11032068896272361720386640936960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2939157708089532431139423368773631 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F04AtanValue.lo))) = N3.frac (7289637182279) 1099511627776 := root129_rdn_cert (7289637182279 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2758017224068090430096660234240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7289637182518 : Int)-1) * 2758017224068090430096660234240000 < (18285340871981822886553379152470311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2685109263847844349228086340878335 rfl
  have hInt84 : (18285340871981822886553379152470311 : Int) * 1099511627776 ≤ (7289637182518 : Int) * 2758017224068090430096660234240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72907960220246080868573893361664 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F04AtanValue.hi))) = N3.frac (7289637182518) 1099511627776 := root129_rup_cert (7289637182518 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082F04.g.lo = N3.frac (7289637182279) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7289637182279 : Int) * 1099511627776 = (7289637182279 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F04AtanValue.lo))) = q11EdgeS001G035082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082F04.g.hi = N3.frac (3644818591259) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7289637182518 : Int) * 549755813888 = (3644818591259 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F04AtanValue.hi))) = q11EdgeS001G035082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082F04.l.lo = N3.frac (4247175370119) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4247175370119 : Int) * 2199023255552 = (4247175370119 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.lo) = q11EdgeS001G035082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082F04.l.hi = N3.frac (1061793842547) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1061793842547 : Int) * 549755813888 = (1061793842547 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F04LogValue.hi) = q11EdgeS001G035082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082F04.a.lo = N3.frac (53313151849) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (53313151849 : Int) * 34359738368 = (53313151849 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS001G035082F04AtanValue.lo = q11EdgeS001G035082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082F04.a.hi = N3.frac (853010429585) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (853010429585 : Int) * 549755813888 = (853010429585 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G035082F04AtanValue.hi = q11EdgeS001G035082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082F04_exact : edge (q11EdgeS001G035082X + frequencyEdge 4) q11EdgeS001G035082Y = q11EdgeS001G035082F04 := by
  rw [q11EdgeS001G035082F04U_exact]
  exact q11EdgeS001G035082F04AtU_exact

end Li2Lean.P0.Q11Data
end
