/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G021.Coordinates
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
def q11EdgeS001G021082F03U : Rat := ((47310915007218139941 : Rat) / 8017826439554045000)
def q11EdgeS001G021082F03LogArgument : Rat := ((2239070547873541549541613574207859483481 : Rat) / 64285540814811894020098475862025000000)
def q11EdgeS001G021082F03AtanArgument : Rat := ((15770305002406046647 : Rat) / 288264742000000000)
theorem q11EdgeS001G021082F03U_exact : q11EdgeS001G021082X + frequencyEdge 3 = q11EdgeS001G021082F03U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 2 + (7 : Int) * 8017826439554045000) * (8017826439554045000 : Int) = (47310915007218139941 : Int) * 8017826439554045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G021082X + frequencyEdge 3) = N3.frac (47310915007218139941) (8017826439554045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082F03U = N3.frac (47310915007218139941) (8017826439554045000) := rfl
  have hInt9 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (47310915007218139941 : Int) * 8017826439554045000 = (47310915007218139941 : Int) * 8017826439554045000 := rfl
  have hBridge12 : (q11EdgeS001G021082X + frequencyEdge 3) = q11EdgeS001G021082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082F03LogArgument_exact : q11EdgeS001G021082F03U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082F03LogArgument := by
  have hBridge1 : q11EdgeS001G021082F03U = N3.frac (47310915007218139941) (8017826439554045000) := rfl
  have hInt2 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47310915007218139941 : Int) * (47310915007218139941 : Int) * (64285540814811894020098475862025000000 : Int) = (2238322678820218610465613574207859483481 : Int) * 8017826439554045000 * 8017826439554045000 := rfl
  have hBridge6 : (q11EdgeS001G021082F03U * q11EdgeS001G021082F03U) = N3.frac (2238322678820218610465613574207859483481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03U ^ 2) = (q11EdgeS001G021082F03U * q11EdgeS001G021082F03U) := pow_two q11EdgeS001G021082F03U
  have hBridge8 : (q11EdgeS001G021082F03U ^ 2) = N3.frac (2238322678820218610465613574207859483481) (64285540814811894020098475862025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt10 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172958845200000 : Int) * (172958845200000 : Int) * (2571421632592475760803939034481 : Int) = (29914762132917563040000000000 : Int) * 1603565287910809 * 1603565287910809 := rfl
  have hBridge14 : (q11EdgeS001G021082Y * q11EdgeS001G021082Y) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G021082Y ^ 2) = (q11EdgeS001G021082Y * q11EdgeS001G021082Y) := pow_two q11EdgeS001G021082Y
  have hBridge16 : (q11EdgeS001G021082Y ^ 2) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := hBridge15.trans hBridge14
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2238322678820218610465613574207859483481 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 64285540814811894020098475862025000000) * (64285540814811894020098475862025000000 : Int) = (2239070547873541549541613574207859483481 : Int) * 64285540814811894020098475862025000000 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082F03U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (2239070547873541549541613574207859483481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082F03LogArgument = N3.frac (2239070547873541549541613574207859483481) (64285540814811894020098475862025000000) := rfl
  have hInt23 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2239070547873541549541613574207859483481 : Int) * 64285540814811894020098475862025000000 = (2239070547873541549541613574207859483481 : Int) * 64285540814811894020098475862025000000 := rfl
  have hBridge26 : ((q11EdgeS001G021082F03U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082F03AtanArgument_exact : q11EdgeS001G021082F03U / q11EdgeS001G021082Y = q11EdgeS001G021082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G021082F03U = N3.frac (47310915007218139941) (8017826439554045000) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47310915007218139941 : Int) * 1603565287910809 * (288264742000000000 : Int) = (15770305002406046647 : Int) * 8017826439554045000 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082F03U / q11EdgeS001G021082Y) = N3.frac (15770305002406046647) (288264742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082F03AtanArgument = N3.frac (15770305002406046647) (288264742000000000) := rfl
  have hInt10 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15770305002406046647 : Int) * 288264742000000000 = (15770305002406046647 : Int) * 288264742000000000 := rfl
  have hBridge13 : (q11EdgeS001G021082F03U / q11EdgeS001G021082Y) = q11EdgeS001G021082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082F03LogK : Int := 5
def q11EdgeS001G021082F03LogDown : Rat := ((1196752445997 : Rat) / 1099511627776)
def q11EdgeS001G021082F03LogUp : Rat := ((598376222999 : Rat) / 549755813888)
def q11EdgeS001G021082F03LogY : Rat := ((97240818221 : Rat) / 2296264073773)
theorem q11EdgeS001G021082F03LogK_exact : logRed q11EdgeS001G021082F03LogArgument = q11EdgeS001G021082F03LogK := by
  have hBridge1 : q11EdgeS001G021082F03LogArgument = N3.frac (2239070547873541549541613574207859483481) (64285540814811894020098475862025000000) := rfl
  have hInt2 : (64285540814811894020098475862025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11013596111974350539104372444063594921 : Int) * 2239070547873541549541613574207859483481 + (-383604436828730977422142382684078187563 : Int) * 64285540814811894020098475862025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082F03LogArgument.num = (2239070547873541549541613574207859483481 : Int) ∧ q11EdgeS001G021082F03LogArgument.den = (64285540814811894020098475862025000000 : Nat) := N3.canonical hInt2 (11013596111974350539104372444063594921) (-383604436828730977422142382684078187563) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2239070547873541549541613574207859483481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2239070547873541549541613574207859483481 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2239070547873541549541613574207859483481 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64285540814811894020098475862025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64285540814811894020098475862025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64285540814811894020098475862025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2057137306073980608643151227584800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2239070547873541549541613574207859483481 : Int) * 1 * (2057137306073980608643151227584800000000 : Int) = (2239070547873541549541613574207859483481 : Int) * 64285540814811894020098475862025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082F03LogArgument / pow2z (5 : Int)) = N3.frac (2239070547873541549541613574207859483481) (2057137306073980608643151227584800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2057137306073980608643151227584800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2057137306073980608643151227584799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2239070547873541549541613574207859483481 : Int) * 3 ≤ (4 : Int) * 2057137306073980608643151227584800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1511337580675297785947764187715621549557 rfl
  have hBridge42 : (q11EdgeS001G021082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2057137306073980608643151227584800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2057137306073980608643151227584799999999 rfl
  have hInt45 : (2 : Int) * 2057137306073980608643151227584800000000 ≤ (2239070547873541549541613574207859483481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2602937031472663431338538267453978450443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 125 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G021082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2239070547873541549541613574207859483481 : Int) - (Nat.log2 64285540814811894020098475862025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G021082F03LogDown_exact : rdn (q11EdgeS001G021082F03LogArgument / pow2z q11EdgeS001G021082F03LogK) = q11EdgeS001G021082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G021082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G021082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F03LogArgument = N3.frac (2239070547873541549541613574207859483481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2057137306073980608643151227584800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2239070547873541549541613574207859483481 : Int) * 1 * (2057137306073980608643151227584800000000 : Int) = (2239070547873541549541613574207859483481 : Int) * 64285540814811894020098475862025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F03LogArgument / pow2z q11EdgeS001G021082F03LogK) = N3.frac (2239070547873541549541613574207859483481) (2057137306073980608643151227584800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2057137306073980608643151227584800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196752445997 : Int) * 2057137306073980608643151227584800000000 ≤ (2239070547873541549541613574207859483481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2022266106430856692778331716827292768256 rfl
  have hInt18 : (2239070547873541549541613574207859483481 : Int) * 1099511627776 < ((1196752445997 : Int)+1) * 2057137306073980608643151227584800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34871199643123915864819510757507231743 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082F03LogArgument / pow2z q11EdgeS001G021082F03LogK)) = N3.frac (1196752445997) 1099511627776 := root129_rdn_cert (1196752445997 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082F03LogDown = N3.frac (1196752445997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196752445997 : Int) * 1099511627776 = (1196752445997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082F03LogArgument / pow2z q11EdgeS001G021082F03LogK)) = q11EdgeS001G021082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082F03LogUp_exact : rup (q11EdgeS001G021082F03LogArgument / pow2z q11EdgeS001G021082F03LogK) = q11EdgeS001G021082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G021082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G021082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F03LogArgument = N3.frac (2239070547873541549541613574207859483481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2057137306073980608643151227584800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2239070547873541549541613574207859483481 : Int) * 1 * (2057137306073980608643151227584800000000 : Int) = (2239070547873541549541613574207859483481 : Int) * 64285540814811894020098475862025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F03LogArgument / pow2z q11EdgeS001G021082F03LogK) = N3.frac (2239070547873541549541613574207859483481) (2057137306073980608643151227584800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2057137306073980608643151227584800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196752445998 : Int)-1) * 2057137306073980608643151227584800000000 < (2239070547873541549541613574207859483481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2022266106430856692778331716827292768255 rfl
  have hInt18 : (2239070547873541549541613574207859483481 : Int) * 1099511627776 ≤ (1196752445998 : Int) * 2057137306073980608643151227584800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34871199643123915864819510757507231744 rfl
  have hBridge19 : (rup (q11EdgeS001G021082F03LogArgument / pow2z q11EdgeS001G021082F03LogK)) = N3.frac (1196752445998) 1099511627776 := root129_rup_cert (1196752445998 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082F03LogUp = N3.frac (598376222999) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196752445998 : Int) * 549755813888 = (598376222999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082F03LogArgument / pow2z q11EdgeS001G021082F03LogK)) = q11EdgeS001G021082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082F03LogY_exact : logCoordinate q11EdgeS001G021082F03LogDown = q11EdgeS001G021082F03LogY := by
  have hBridge1 : q11EdgeS001G021082F03LogDown = N3.frac (1196752445997) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1196752445997 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (97240818221 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082F03LogDown - (1 : Rat)) = N3.frac (97240818221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1196752445997 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2296264073773 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082F03LogDown + (1 : Rat)) = N3.frac (2296264073773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97240818221 : Int) * 1099511627776 * (2296264073773 : Int) = (97240818221 : Int) * 1099511627776 * (2296264073773 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082F03LogDown - (1 : Rat)) / (q11EdgeS001G021082F03LogDown + (1 : Rat))) = N3.frac (97240818221) (2296264073773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082F03LogDown = ((q11EdgeS001G021082F03LogDown - (1 : Rat)) / (q11EdgeS001G021082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082F03LogDown = N3.frac (97240818221) (2296264073773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt23 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97240818221 : Int) * 2296264073773 = (97240818221 : Int) * 2296264073773 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082F03LogDown = q11EdgeS001G021082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082F03LogH0 : Rat := ((14131275360982716326736169103980966549603181669504186409400812374500733518666028248866990390005722699598277168838493910118018252 : Rat) / 14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785)
def q11EdgeS001G021082F03LogH1 : Rat := ((893766913590374984208736481129596493756348150234079945458640252551148805882505472187623963054176536387 : Rat) / 2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665)
def q11EdgeS001G021082F03LogH2 : Rat := ((101723417501332622543064034287408956808604466275764175451326070177065068461152 : Rat) / 507965510197006650833692416387120437532969149417240082074119040393709063080385)
def q11EdgeS001G021082F03LogH3 : Rat := ((2756314275937114899131170385342714317111918206760415 : Rat) / 19267286666609477005237225154749082043660795806199813)
def q11EdgeS001G021082F03LogH4 : Rat := ((58086217652060915541454388 : Rat) / 522010040953556785059097371)
def q11EdgeS001G021082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082F03LogP1 : Rat := ((9455776728289565604841 : Rat) / 5272828696500573586455529)
def q11EdgeS001G021082F03LogP2 : Rat := ((89411713535262521399053392120002934162635281 : Rat) / 27802722462639937958495274393577318966321494669841)
def q11EdgeS001G021082F03LogP3 : Rat := ((845457200083228514125479584828417929160844250117038755005250995321 : Rat) / 146598992841848961279564910934233892505907402429217916904507659565284000889)
def q11EdgeS001G021082F03LogP4 : Rat := ((7994454517311847172483007550292418335767102033951894892712083291488081810279142625948961 : Rat) / 772991376334583376350295498797054208649766895094981566528693696069146992459863593831548173594965281)
def q11EdgeS001G021082F03LogP5 : Rat := ((75593776980166756669936694501418336627282247282456793122180015754156877672166544542577364485109423913560520201 : Rat) / 4075851111284465589575403779322712352474036167899369788937329625344588295440640710454107140401277167003177166225208605488649)
def q11EdgeS001G021082F03LogP6 : Rat := ((714797877172572293032303822455928560417208923318843314986586583463703238227950570269019401819227775399498673409788903661861163893041 : Rat) / 21491264702244482988372165890539314549445981382757191155093445838043328292912746178354187253169734923115258647270796587705152596072619363074952790321)
theorem q11EdgeS001G021082F03LogH6_exact : hsum (q11EdgeS001G021082F03LogY ^ 2) 6 0 = q11EdgeS001G021082F03LogH6 := by
  have hBridge1 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt2 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge6 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge8 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082F03LogH5_exact : hsum (q11EdgeS001G021082F03LogY ^ 2) 5 1 = q11EdgeS001G021082F03LogH5 := by
  have hBridge1 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt2 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge6 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge8 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9455776728289565604841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5272828696500573586455529 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH6)) = q11EdgeS001G021082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F03LogY ^ 2) 5 0 q11EdgeS001G021082F03LogH6 q11EdgeS001G021082F03LogH5 q11EdgeS001G021082F03LogH6_exact hBridge32
theorem q11EdgeS001G021082F03LogH4_exact : hsum (q11EdgeS001G021082F03LogY ^ 2) 4 2 = q11EdgeS001G021082F03LogH4 := by
  have hBridge1 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt2 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge6 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge8 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F03LogH4 = N3.frac (58086217652060915541454388) (522010040953556785059097371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58001115661506309451010819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9455776728289565604841 : Int) * (1 : Int) * (58001115661506309451010819 : Int) = (9455776728289565604841 : Int) * 5272828696500573586455529 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH5) = N3.frac (9455776728289565604841) (58001115661506309451010819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58001115661506309451010819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522010040953556785059097371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58001115661506309451010819 + (9455776728289565604841 : Int) * 9) * (522010040953556785059097371 : Int) = (58086217652060915541454388 : Int) * 9 * 58001115661506309451010819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH5)) = N3.frac (58086217652060915541454388) (522010040953556785059097371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522010040953556785059097371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522010040953556785059097371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58086217652060915541454388 : Int) * 522010040953556785059097371 = (58086217652060915541454388 : Int) * 522010040953556785059097371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH5)) = q11EdgeS001G021082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F03LogY ^ 2) 4 1 q11EdgeS001G021082F03LogH5 q11EdgeS001G021082F03LogH4 q11EdgeS001G021082F03LogH5_exact hBridge32
theorem q11EdgeS001G021082F03LogH3_exact : hsum (q11EdgeS001G021082F03LogY ^ 2) 3 3 = q11EdgeS001G021082F03LogH3 := by
  have hBridge1 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt2 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge6 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge8 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F03LogH3 = N3.frac (2756314275937114899131170385342714317111918206760415) (19267286666609477005237225154749082043660795806199813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F03LogH4 = N3.frac (58086217652060915541454388) (522010040953556785059097371) := rfl
  have hInt19 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522010040953556785059097371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2752469523801353857891032164964154577665827972314259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9455776728289565604841 : Int) * (58086217652060915541454388 : Int) * (2752469523801353857891032164964154577665827972314259 : Int) = (549250305108720177162602911222819920870033492308 : Int) * 5272828696500573586455529 * 522010040953556785059097371 := rfl
  have hBridge23 : ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH4) = N3.frac (549250305108720177162602911222819920870033492308) (2752469523801353857891032164964154577665827972314259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2752469523801353857891032164964154577665827972314259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19267286666609477005237225154749082043660795806199813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2752469523801353857891032164964154577665827972314259 + (549250305108720177162602911222819920870033492308 : Int) * 7) * (19267286666609477005237225154749082043660795806199813 : Int) = (2756314275937114899131170385342714317111918206760415 : Int) * 7 * 2752469523801353857891032164964154577665827972314259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH4)) = N3.frac (2756314275937114899131170385342714317111918206760415) (19267286666609477005237225154749082043660795806199813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19267286666609477005237225154749082043660795806199813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19267286666609477005237225154749082043660795806199813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2756314275937114899131170385342714317111918206760415 : Int) * 19267286666609477005237225154749082043660795806199813 = (2756314275937114899131170385342714317111918206760415 : Int) * 19267286666609477005237225154749082043660795806199813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH4)) = q11EdgeS001G021082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F03LogY ^ 2) 3 2 q11EdgeS001G021082F03LogH4 q11EdgeS001G021082F03LogH3 q11EdgeS001G021082F03LogH4_exact hBridge32
theorem q11EdgeS001G021082F03LogH2_exact : hsum (q11EdgeS001G021082F03LogY ^ 2) 2 4 = q11EdgeS001G021082F03LogH2 := by
  have hBridge1 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt2 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge6 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge8 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F03LogH2 = N3.frac (101723417501332622543064034287408956808604466275764175451326070177065068461152) (507965510197006650833692416387120437532969149417240082074119040393709063080385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F03LogH3 = N3.frac (2756314275937114899131170385342714317111918206760415) (19267286666609477005237225154749082043660795806199813) := rfl
  have hInt19 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19267286666609477005237225154749082043660795806199813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101593102039401330166738483277424087506593829883448016414823808078741812616077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9455776728289565604841 : Int) * (2756314275937114899131170385342714317111918206760415 : Int) * (101593102039401330166738483277424087506593829883448016414823808078741812616077 : Int) = (26063092386258475265110201996973860402127278463231807300452419664651169015 : Int) * 5272828696500573586455529 * 19267286666609477005237225154749082043660795806199813 := rfl
  have hBridge23 : ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH3) = N3.frac (26063092386258475265110201996973860402127278463231807300452419664651169015) (101593102039401330166738483277424087506593829883448016414823808078741812616077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101593102039401330166738483277424087506593829883448016414823808078741812616077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (507965510197006650833692416387120437532969149417240082074119040393709063080385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101593102039401330166738483277424087506593829883448016414823808078741812616077 + (26063092386258475265110201996973860402127278463231807300452419664651169015 : Int) * 5) * (507965510197006650833692416387120437532969149417240082074119040393709063080385 : Int) = (101723417501332622543064034287408956808604466275764175451326070177065068461152 : Int) * 5 * 101593102039401330166738483277424087506593829883448016414823808078741812616077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH3)) = N3.frac (101723417501332622543064034287408956808604466275764175451326070177065068461152) (507965510197006650833692416387120437532969149417240082074119040393709063080385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (507965510197006650833692416387120437532969149417240082074119040393709063080385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507965510197006650833692416387120437532969149417240082074119040393709063080385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101723417501332622543064034287408956808604466275764175451326070177065068461152 : Int) * 507965510197006650833692416387120437532969149417240082074119040393709063080385 = (101723417501332622543064034287408956808604466275764175451326070177065068461152 : Int) * 507965510197006650833692416387120437532969149417240082074119040393709063080385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH3)) = q11EdgeS001G021082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F03LogY ^ 2) 2 3 q11EdgeS001G021082F03LogH3 q11EdgeS001G021082F03LogH2 q11EdgeS001G021082F03LogH3_exact hBridge32
theorem q11EdgeS001G021082F03LogH1_exact : hsum (q11EdgeS001G021082F03LogY ^ 2) 1 5 = q11EdgeS001G021082F03LogH1 := by
  have hBridge1 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt2 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge6 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge8 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F03LogH1 = N3.frac (893766913590374984208736481129596493756348150234079945458640252551148805882505472187623963054176536387) (2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F03LogH2 = N3.frac (101723417501332622543064034287408956808604466275764175451326070177065068461152) (507965510197006650833692416387120437532969149417240082074119040393709063080385) := rfl
  have hInt19 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (507965510197006650833692416387120437532969149417240082074119040393709063080385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9455776728289565604841 : Int) * (101723417501332622543064034287408956808604466275764175451326070177065068461152 : Int) * (2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 : Int) = (961873923931184524145180018998882765867386399376236117999033591284029591363021312185822551991636832 : Int) * 5272828696500573586455529 * 507965510197006650833692416387120437532969149417240082074119040393709063080385 := rfl
  have hBridge23 : ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH2) = N3.frac (961873923931184524145180018998882765867386399376236117999033591284029591363021312185822551991636832) (2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 + (961873923931184524145180018998882765867386399376236117999033591284029591363021312185822551991636832 : Int) * 3) * (2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 : Int) = (893766913590374984208736481129596493756348150234079945458640252551148805882505472187623963054176536387 : Int) * 3 * 2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH2)) = N3.frac (893766913590374984208736481129596493756348150234079945458640252551148805882505472187623963054176536387) (2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (893766913590374984208736481129596493756348150234079945458640252551148805882505472187623963054176536387 : Int) * 2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 = (893766913590374984208736481129596493756348150234079945458640252551148805882505472187623963054176536387 : Int) * 2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH2)) = q11EdgeS001G021082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F03LogY ^ 2) 1 4 q11EdgeS001G021082F03LogH2 q11EdgeS001G021082F03LogH1 q11EdgeS001G021082F03LogH2_exact hBridge32
theorem q11EdgeS001G021082F03LogH0_exact : hsum (q11EdgeS001G021082F03LogY ^ 2) 0 6 = q11EdgeS001G021082F03LogH0 := by
  have hBridge1 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt2 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge6 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge8 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082F03LogH0 = N3.frac (14131275360982716326736169103980966549603181669504186409400812374500733518666028248866990390005722699598277168838493910118018252) (14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082F03LogH1 = N3.frac (893766913590374984208736481129596493756348150234079945458640252551148805882505472187623963054176536387) (2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665) := rfl
  have hInt19 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9455776728289565604841 : Int) * (893766913590374984208736481129596493756348150234079945458640252551148805882505472187623963054176536387 : Int) * (14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 : Int) = (8451260382043058857395008627768248280646347732870090732965222681735074964208187143509148515297315932268287868146092099849467 : Int) * 5272828696500573586455529 * 2678415118999331399053773903331792832971442291504111128021923656879594328873427352626314421506554698665 := rfl
  have hBridge23 : ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH1) = N3.frac (8451260382043058857395008627768248280646347732870090732965222681735074964208187143509148515297315932268287868146092099849467) (14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 + (8451260382043058857395008627768248280646347732870090732965222681735074964208187143509148515297315932268287868146092099849467 : Int) * 1) * (14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 : Int) = (14131275360982716326736169103980966549603181669504186409400812374500733518666028248866990390005722699598277168838493910118018252 : Int) * 1 * 14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH1)) = N3.frac (14131275360982716326736169103980966549603181669504186409400812374500733518666028248866990390005722699598277168838493910118018252) (14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14131275360982716326736169103980966549603181669504186409400812374500733518666028248866990390005722699598277168838493910118018252 : Int) * 14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 = (14131275360982716326736169103980966549603181669504186409400812374500733518666028248866990390005722699598277168838493910118018252 : Int) * 14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082F03LogY ^ 2) * q11EdgeS001G021082F03LogH1)) = q11EdgeS001G021082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082F03LogY ^ 2) 0 5 q11EdgeS001G021082F03LogH1 q11EdgeS001G021082F03LogH0 q11EdgeS001G021082F03LogH1_exact hBridge32
theorem q11EdgeS001G021082F03LogP0_exact : (q11EdgeS001G021082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082F03LogP0 := by
  have hBridge1 : q11EdgeS001G021082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082F03LogP1_exact : (q11EdgeS001G021082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082F03LogP1 := by
  have hBridge1 : q11EdgeS001G021082F03LogP1 = N3.frac (9455776728289565604841) (5272828696500573586455529) := rfl
  have hBridge2 : q11EdgeS001G021082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt4 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge8 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge10 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9455776728289565604841 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 1 * 5272828696500573586455529 := rfl
  have hBridge15 : (q11EdgeS001G021082F03LogP0 * (q11EdgeS001G021082F03LogY ^ 2)) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9455776728289565604841 : Int) * 5272828696500573586455529 = (9455776728289565604841 : Int) * 5272828696500573586455529 := rfl
  have hBridge19 : (q11EdgeS001G021082F03LogP0 * (q11EdgeS001G021082F03LogY ^ 2)) = q11EdgeS001G021082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F03LogY ^ 2) 0 q11EdgeS001G021082F03LogP0 q11EdgeS001G021082F03LogP1 q11EdgeS001G021082F03LogP0_exact hBridge19
theorem q11EdgeS001G021082F03LogP2_exact : (q11EdgeS001G021082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082F03LogP2 := by
  have hBridge1 : q11EdgeS001G021082F03LogP2 = N3.frac (89411713535262521399053392120002934162635281) (27802722462639937958495274393577318966321494669841) := rfl
  have hBridge2 : q11EdgeS001G021082F03LogP1 = N3.frac (9455776728289565604841) (5272828696500573586455529) := rfl
  have hBridge3 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt4 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge8 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge10 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge9.trans hBridge8
  have hInt11 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27802722462639937958495274393577318966321494669841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9455776728289565604841 : Int) * (9455776728289565604841 : Int) * (27802722462639937958495274393577318966321494669841 : Int) = (89411713535262521399053392120002934162635281 : Int) * 5272828696500573586455529 * 5272828696500573586455529 := rfl
  have hBridge15 : (q11EdgeS001G021082F03LogP1 * (q11EdgeS001G021082F03LogY ^ 2)) = N3.frac (89411713535262521399053392120002934162635281) (27802722462639937958495274393577318966321494669841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27802722462639937958495274393577318966321494669841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27802722462639937958495274393577318966321494669841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89411713535262521399053392120002934162635281 : Int) * 27802722462639937958495274393577318966321494669841 = (89411713535262521399053392120002934162635281 : Int) * 27802722462639937958495274393577318966321494669841 := rfl
  have hBridge19 : (q11EdgeS001G021082F03LogP1 * (q11EdgeS001G021082F03LogY ^ 2)) = q11EdgeS001G021082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F03LogY ^ 2) 1 q11EdgeS001G021082F03LogP1 q11EdgeS001G021082F03LogP2 q11EdgeS001G021082F03LogP1_exact hBridge19
theorem q11EdgeS001G021082F03LogP3_exact : (q11EdgeS001G021082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082F03LogP3 := by
  have hBridge1 : q11EdgeS001G021082F03LogP3 = N3.frac (845457200083228514125479584828417929160844250117038755005250995321) (146598992841848961279564910934233892505907402429217916904507659565284000889) := rfl
  have hBridge2 : q11EdgeS001G021082F03LogP2 = N3.frac (89411713535262521399053392120002934162635281) (27802722462639937958495274393577318966321494669841) := rfl
  have hBridge3 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt4 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge8 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge10 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge9.trans hBridge8
  have hInt11 : (27802722462639937958495274393577318966321494669841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146598992841848961279564910934233892505907402429217916904507659565284000889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89411713535262521399053392120002934162635281 : Int) * (9455776728289565604841 : Int) * (146598992841848961279564910934233892505907402429217916904507659565284000889 : Int) = (845457200083228514125479584828417929160844250117038755005250995321 : Int) * 27802722462639937958495274393577318966321494669841 * 5272828696500573586455529 := rfl
  have hBridge15 : (q11EdgeS001G021082F03LogP2 * (q11EdgeS001G021082F03LogY ^ 2)) = N3.frac (845457200083228514125479584828417929160844250117038755005250995321) (146598992841848961279564910934233892505907402429217916904507659565284000889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146598992841848961279564910934233892505907402429217916904507659565284000889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146598992841848961279564910934233892505907402429217916904507659565284000889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (845457200083228514125479584828417929160844250117038755005250995321 : Int) * 146598992841848961279564910934233892505907402429217916904507659565284000889 = (845457200083228514125479584828417929160844250117038755005250995321 : Int) * 146598992841848961279564910934233892505907402429217916904507659565284000889 := rfl
  have hBridge19 : (q11EdgeS001G021082F03LogP2 * (q11EdgeS001G021082F03LogY ^ 2)) = q11EdgeS001G021082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F03LogY ^ 2) 2 q11EdgeS001G021082F03LogP2 q11EdgeS001G021082F03LogP3 q11EdgeS001G021082F03LogP2_exact hBridge19
theorem q11EdgeS001G021082F03LogP4_exact : (q11EdgeS001G021082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082F03LogP4 := by
  have hBridge1 : q11EdgeS001G021082F03LogP4 = N3.frac (7994454517311847172483007550292418335767102033951894892712083291488081810279142625948961) (772991376334583376350295498797054208649766895094981566528693696069146992459863593831548173594965281) := rfl
  have hBridge2 : q11EdgeS001G021082F03LogP3 = N3.frac (845457200083228514125479584828417929160844250117038755005250995321) (146598992841848961279564910934233892505907402429217916904507659565284000889) := rfl
  have hBridge3 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt4 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge8 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge10 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge9.trans hBridge8
  have hInt11 : (146598992841848961279564910934233892505907402429217916904507659565284000889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (772991376334583376350295498797054208649766895094981566528693696069146992459863593831548173594965281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (845457200083228514125479584828417929160844250117038755005250995321 : Int) * (9455776728289565604841 : Int) * (772991376334583376350295498797054208649766895094981566528693696069146992459863593831548173594965281 : Int) = (7994454517311847172483007550292418335767102033951894892712083291488081810279142625948961 : Int) * 146598992841848961279564910934233892505907402429217916904507659565284000889 * 5272828696500573586455529 := rfl
  have hBridge15 : (q11EdgeS001G021082F03LogP3 * (q11EdgeS001G021082F03LogY ^ 2)) = N3.frac (7994454517311847172483007550292418335767102033951894892712083291488081810279142625948961) (772991376334583376350295498797054208649766895094981566528693696069146992459863593831548173594965281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (772991376334583376350295498797054208649766895094981566528693696069146992459863593831548173594965281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (772991376334583376350295498797054208649766895094981566528693696069146992459863593831548173594965281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7994454517311847172483007550292418335767102033951894892712083291488081810279142625948961 : Int) * 772991376334583376350295498797054208649766895094981566528693696069146992459863593831548173594965281 = (7994454517311847172483007550292418335767102033951894892712083291488081810279142625948961 : Int) * 772991376334583376350295498797054208649766895094981566528693696069146992459863593831548173594965281 := rfl
  have hBridge19 : (q11EdgeS001G021082F03LogP3 * (q11EdgeS001G021082F03LogY ^ 2)) = q11EdgeS001G021082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F03LogY ^ 2) 3 q11EdgeS001G021082F03LogP3 q11EdgeS001G021082F03LogP4 q11EdgeS001G021082F03LogP3_exact hBridge19
theorem q11EdgeS001G021082F03LogP5_exact : (q11EdgeS001G021082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082F03LogP5 := by
  have hBridge1 : q11EdgeS001G021082F03LogP5 = N3.frac (75593776980166756669936694501418336627282247282456793122180015754156877672166544542577364485109423913560520201) (4075851111284465589575403779322712352474036167899369788937329625344588295440640710454107140401277167003177166225208605488649) := rfl
  have hBridge2 : q11EdgeS001G021082F03LogP4 = N3.frac (7994454517311847172483007550292418335767102033951894892712083291488081810279142625948961) (772991376334583376350295498797054208649766895094981566528693696069146992459863593831548173594965281) := rfl
  have hBridge3 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt4 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge8 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge10 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge9.trans hBridge8
  have hInt11 : (772991376334583376350295498797054208649766895094981566528693696069146992459863593831548173594965281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4075851111284465589575403779322712352474036167899369788937329625344588295440640710454107140401277167003177166225208605488649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7994454517311847172483007550292418335767102033951894892712083291488081810279142625948961 : Int) * (9455776728289565604841 : Int) * (4075851111284465589575403779322712352474036167899369788937329625344588295440640710454107140401277167003177166225208605488649 : Int) = (75593776980166756669936694501418336627282247282456793122180015754156877672166544542577364485109423913560520201 : Int) * 772991376334583376350295498797054208649766895094981566528693696069146992459863593831548173594965281 * 5272828696500573586455529 := rfl
  have hBridge15 : (q11EdgeS001G021082F03LogP4 * (q11EdgeS001G021082F03LogY ^ 2)) = N3.frac (75593776980166756669936694501418336627282247282456793122180015754156877672166544542577364485109423913560520201) (4075851111284465589575403779322712352474036167899369788937329625344588295440640710454107140401277167003177166225208605488649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4075851111284465589575403779322712352474036167899369788937329625344588295440640710454107140401277167003177166225208605488649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4075851111284465589575403779322712352474036167899369788937329625344588295440640710454107140401277167003177166225208605488649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75593776980166756669936694501418336627282247282456793122180015754156877672166544542577364485109423913560520201 : Int) * 4075851111284465589575403779322712352474036167899369788937329625344588295440640710454107140401277167003177166225208605488649 = (75593776980166756669936694501418336627282247282456793122180015754156877672166544542577364485109423913560520201 : Int) * 4075851111284465589575403779322712352474036167899369788937329625344588295440640710454107140401277167003177166225208605488649 := rfl
  have hBridge19 : (q11EdgeS001G021082F03LogP4 * (q11EdgeS001G021082F03LogY ^ 2)) = q11EdgeS001G021082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F03LogY ^ 2) 4 q11EdgeS001G021082F03LogP4 q11EdgeS001G021082F03LogP5 q11EdgeS001G021082F03LogP4_exact hBridge19
theorem q11EdgeS001G021082F03LogP6_exact : (q11EdgeS001G021082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082F03LogP6 := by
  have hBridge1 : q11EdgeS001G021082F03LogP6 = N3.frac (714797877172572293032303822455928560417208923318843314986586583463703238227950570269019401819227775399498673409788903661861163893041) (21491264702244482988372165890539314549445981382757191155093445838043328292912746178354187253169734923115258647270796587705152596072619363074952790321) := rfl
  have hBridge2 : q11EdgeS001G021082F03LogP5 = N3.frac (75593776980166756669936694501418336627282247282456793122180015754156877672166544542577364485109423913560520201) (4075851111284465589575403779322712352474036167899369788937329625344588295440640710454107140401277167003177166225208605488649) := rfl
  have hBridge3 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hInt4 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge8 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge10 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge9.trans hBridge8
  have hInt11 : (4075851111284465589575403779322712352474036167899369788937329625344588295440640710454107140401277167003177166225208605488649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21491264702244482988372165890539314549445981382757191155093445838043328292912746178354187253169734923115258647270796587705152596072619363074952790321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75593776980166756669936694501418336627282247282456793122180015754156877672166544542577364485109423913560520201 : Int) * (9455776728289565604841 : Int) * (21491264702244482988372165890539314549445981382757191155093445838043328292912746178354187253169734923115258647270796587705152596072619363074952790321 : Int) = (714797877172572293032303822455928560417208923318843314986586583463703238227950570269019401819227775399498673409788903661861163893041 : Int) * 4075851111284465589575403779322712352474036167899369788937329625344588295440640710454107140401277167003177166225208605488649 * 5272828696500573586455529 := rfl
  have hBridge15 : (q11EdgeS001G021082F03LogP5 * (q11EdgeS001G021082F03LogY ^ 2)) = N3.frac (714797877172572293032303822455928560417208923318843314986586583463703238227950570269019401819227775399498673409788903661861163893041) (21491264702244482988372165890539314549445981382757191155093445838043328292912746178354187253169734923115258647270796587705152596072619363074952790321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21491264702244482988372165890539314549445981382757191155093445838043328292912746178354187253169734923115258647270796587705152596072619363074952790321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21491264702244482988372165890539314549445981382757191155093445838043328292912746178354187253169734923115258647270796587705152596072619363074952790321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (714797877172572293032303822455928560417208923318843314986586583463703238227950570269019401819227775399498673409788903661861163893041 : Int) * 21491264702244482988372165890539314549445981382757191155093445838043328292912746178354187253169734923115258647270796587705152596072619363074952790321 = (714797877172572293032303822455928560417208923318843314986586583463703238227950570269019401819227775399498673409788903661861163893041 : Int) * 21491264702244482988372165890539314549445981382757191155093445838043328292912746178354187253169734923115258647270796587705152596072619363074952790321 := rfl
  have hBridge19 : (q11EdgeS001G021082F03LogP5 * (q11EdgeS001G021082F03LogY ^ 2)) = q11EdgeS001G021082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F03LogY ^ 2) 5 q11EdgeS001G021082F03LogP5 q11EdgeS001G021082F03LogP6 q11EdgeS001G021082F03LogP5_exact hBridge19
def q11EdgeS001G021082F03LogPositive : QI := ⟨((3903795571941 : Rat) / 1099511627776), ((3903795571943 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G021082F03LogPositive_exact : logPos q11EdgeS001G021082F03LogArgument q11EdgeS001G021082F03LogK = q11EdgeS001G021082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082F03LogArgument q11EdgeS001G021082F03LogK q11EdgeS001G021082F03LogDown q11EdgeS001G021082F03LogUp q11EdgeS001G021082F03LogY q11EdgeS001G021082F03LogH0 q11EdgeS001G021082F03LogP6 q11EdgeS001G021082F03LogPositive
    q11EdgeS001G021082F03LogDown_exact q11EdgeS001G021082F03LogUp_exact q11EdgeS001G021082F03LogY_exact q11EdgeS001G021082F03LogH0_exact q11EdgeS001G021082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F03LogDown = N3.frac (1196752445997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082F03LogUp = N3.frac (598376222999) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G021082F03LogY = N3.frac (97240818221) (2296264073773) := rfl
  have hBridge7 : q11EdgeS001G021082F03LogH0 = N3.frac (14131275360982716326736169103980966549603181669504186409400812374500733518666028248866990390005722699598277168838493910118018252) (14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785) := rfl
  have hBridge8 : q11EdgeS001G021082F03LogP6 = N3.frac (714797877172572293032303822455928560417208923318843314986586583463703238227950570269019401819227775399498673409788903661861163893041) (21491264702244482988372165890539314549445981382757191155093445838043328292912746178354187253169734923115258647270796587705152596072619363074952790321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1196752445997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196752445996 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2296264073773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296264073772 rfl
  have hInt15 : (0 : Int) * 2296264073773 ≤ (97240818221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97240818221 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G021082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97240818221 : Int) * (14131275360982716326736169103980966549603181669504186409400812374500733518666028248866990390005722699598277168838493910118018252 : Int) * (32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805 : Int) = (1374136778608216474250960662066129615693844568407495889835043081638553203719764963356125961721900376181369459899798512021201725499492169692 : Int) * 2296264073773 * 14122824100600673267878774095353198301322535321771316318667847151818998443701820061723481241490425383666008880970347818018168785 := rfl
  have hBridge21 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogH0) = N3.frac (1374136778608216474250960662066129615693844568407495889835043081638553203719764963356125961721900376181369459899798512021201725499492169692) (32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1374136778608216474250960662066129615693844568407495889835043081638553203719764963356125961721900376181369459899798512021201725499492169692 : Int) * (32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805 : Int) = (2748273557216432948501921324132259231387689136814991779670086163277106407439529926712251923443800752362738919799597024042403450998984339384 : Int) * 1 * 32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogH0)) = N3.frac (2748273557216432948501921324132259231387689136814991779670086163277106407439529926712251923443800752362738919799597024042403450998984339384) (32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21491264702244482988372165890539314549445981382757191155093445838043328292912746178354187253169734923115258647270796587705152596072619363074952790321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49349619035709796363493666637653162827325879250173943340705759398557505009167452343544323254436004421583190765398604640778661185640319699197291666242152944351133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97240818221 : Int) * (714797877172572293032303822455928560417208923318843314986586583463703238227950570269019401819227775399498673409788903661861163893041 : Int) * (49349619035709796363493666637653162827325879250173943340705759398557505009167452343544323254436004421583190765398604640778661185640319699197291666242152944351133 : Int) = (69507530438894787793735400880280406927292028832626770816591711015871411140013199564903002720225684810216866155571929022965922688662688567900061 : Int) * 2296264073773 * 21491264702244482988372165890539314549445981382757191155093445838043328292912746178354187253169734923115258647270796587705152596072619363074952790321 := rfl
  have hBridge31 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogP6) = N3.frac (69507530438894787793735400880280406927292028832626770816591711015871411140013199564903002720225684810216866155571929022965922688662688567900061) (49349619035709796363493666637653162827325879250173943340705759398557505009167452343544323254436004421583190765398604640778661185640319699197291666242152944351133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2296264073773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (97240818221 : Int) * (97240818221 : Int) * (5272828696500573586455529 : Int) = (9455776728289565604841 : Int) * 2296264073773 * 2296264073773 := rfl
  have hBridge36 : (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) = N3.frac (9455776728289565604841) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G021082F03LogY ^ 2) = (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogY) := pow_two q11EdgeS001G021082F03LogY
  have hBridge38 : (q11EdgeS001G021082F03LogY ^ 2) = N3.frac (9455776728289565604841) (5272828696500573586455529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5272828696500573586455529 - (9455776728289565604841 : Int) * 1) * (5272828696500573586455529 : Int) = (5263372919772284020850688 : Int) * 1 * 5272828696500573586455529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G021082F03LogY ^ 2)) = N3.frac (5263372919772284020850688) (5272828696500573586455529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49349619035709796363493666637653162827325879250173943340705759398557505009167452343544323254436004421583190765398604640778661185640319699197291666242152944351133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5272828696500573586455529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49261120241971718837464015190549509170736747898326155209318139709119836648332353147961767628071277264161920992312114368022327234283488609070232983722223286091776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5263372919772284020850688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (69507530438894787793735400880280406927292028832626770816591711015871411140013199564903002720225684810216866155571929022965922688662688567900061 : Int) * 5272828696500573586455529 * (49261120241971718837464015190549509170736747898326155209318139709119836648332353147961767628071277264161920992312114368022327234283488609070232983722223286091776 : Int) = (69507530438894787793735400880280406927292028832626770816591711015871411140013199564903002720225684810216866155571929022965922688662688567900061 : Int) * 49349619035709796363493666637653162827325879250173943340705759398557505009167452343544323254436004421583190765398604640778661185640319699197291666242152944351133 * (5263372919772284020850688 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogP6) / ((1 : Rat) - (q11EdgeS001G021082F03LogY ^ 2))) = N3.frac (69507530438894787793735400880280406927292028832626770816591711015871411140013199564903002720225684810216866155571929022965922688662688567900061) (49261120241971718837464015190549509170736747898326155209318139709119836648332353147961767628071277264161920992312114368022327234283488609070232983722223286091776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49261120241971718837464015190549509170736747898326155209318139709119836648332353147961767628071277264161920992312114368022327234283488609070232983722223286091776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24630560120985859418732007595274754585368373949163077604659069854559918324166176573980883814035638632080960496156057184011163617141744304535116491861111643045888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (69507530438894787793735400880280406927292028832626770816591711015871411140013199564903002720225684810216866155571929022965922688662688567900061 : Int) * (24630560120985859418732007595274754585368373949163077604659069854559918324166176573980883814035638632080960496156057184011163617141744304535116491861111643045888 : Int) = (69507530438894787793735400880280406927292028832626770816591711015871411140013199564903002720225684810216866155571929022965922688662688567900061 : Int) * 1 * 49261120241971718837464015190549509170736747898326155209318139709119836648332353147961767628071277264161920992312114368022327234283488609070232983722223286091776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogP6) / ((1 : Rat) - (q11EdgeS001G021082F03LogY ^ 2)))) = N3.frac (69507530438894787793735400880280406927292028832626770816591711015871411140013199564903002720225684810216866155571929022965922688662688567900061) (24630560120985859418732007595274754585368373949163077604659069854559918324166176573980883814035638632080960496156057184011163617141744304535116491861111643045888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G021082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G021082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G021082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G021082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((598376222999 : Int) * 1099511627776 - (1196752445997 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G021082F03LogUp - q11EdgeS001G021082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196752445997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1196752445997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1196752445997 : Int) = (1 : Int) * 1099511627776 * (1196752445997 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G021082F03LogUp - q11EdgeS001G021082F03LogDown) / q11EdgeS001G021082F03LogDown) = N3.frac (1) (1196752445997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24630560120985859418732007595274754585368373949163077604659069854559918324166176573980883814035638632080960496156057184011163617141744304535116491861111643045888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2748273557216432948501921324132259231387689136814991779670086163277106407439529926712251923443800752362738919799597024042403450998984339384 : Int) * 24630560120985859418732007595274754585368373949163077604659069854559918324166176573980883814035638632080960496156057184011163617141744304535116491861111643045888 - (69507530438894787793735400880280406927292028832626770816591711015871411140013199564903002720225684810216866155571929022965922688662688567900061 : Int) * 32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805) * (28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640 : Int) = (2410864769529869579066979759789387448701196051773485287718321466729208756934008495788245908885308541104159882890132772379023300643452186675493209653918676305745577 : Int) * 32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805 * 24630560120985859418732007595274754585368373949163077604659069854559918324166176573980883814035638632080960496156057184011163617141744304535116491861111643045888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogP6) / ((1 : Rat) - (q11EdgeS001G021082F03LogY ^ 2))))) = N3.frac (2410864769529869579066979759789387448701196051773485287718321466729208756934008495788245908885308541104159882890132772379023300643452186675493209653918676305745577) (28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G021082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (542608202738545754025182128382536726877221525407473652522682679787000764168013266428907791237090351487226664982991143179567222171758931574593726121894530252800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2410864769529869579066979759789387448701196051773485287718321466729208756934008495788245908885308541104159882890132772379023300643452186675493209653918676305745577 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640) * (542608202738545754025182128382536726877221525407473652522682679787000764168013266428907791237090351487226664982991143179567222171758931574593726121894530252800000000000000000000 : Int) = (1926520325605197119890977938466956345973842996892441503214365970948189640712691419208568410091766998598395317738196448080473445448571179157153847864089016593069212168514005606213 : Int) * 28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogP6) / ((1 : Rat) - (q11EdgeS001G021082F03LogY ^ 2))))) + ((q11EdgeS001G021082F03LogK : Rat) * L2.lo)) = N3.frac (1926520325605197119890977938466956345973842996892441503214365970948189640712691419208568410091766998598395317738196448080473445448571179157153847864089016593069212168514005606213) (542608202738545754025182128382536726877221525407473652522682679787000764168013266428907791237090351487226664982991143179567222171758931574593726121894530252800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24630560120985859418732007595274754585368373949163077604659069854559918324166176573980883814035638632080960496156057184011163617141744304535116491861111643045888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2748273557216432948501921324132259231387689136814991779670086163277106407439529926712251923443800752362738919799597024042403450998984339384 : Int) * 24630560120985859418732007595274754585368373949163077604659069854559918324166176573980883814035638632080960496156057184011163617141744304535116491861111643045888 + (69507530438894787793735400880280406927292028832626770816591711015871411140013199564903002720225684810216866155571929022965922688662688567900061 : Int) * 32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805) * (28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640 : Int) = (2410864769529869739629375073636347252229972085221225289762908070097049343260860942451205642315799536030096166611464683979984120014608229726774620464729268154886487 : Int) * 32429733602424806774405854310512917880679588531579288188204824149307588573471488329427779343036151781671596046244967937819141905573605775805 * 24630560120985859418732007595274754585368373949163077604659069854559918324166176573980883814035638632080960496156057184011163617141744304535116491861111643045888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogP6) / ((1 : Rat) - (q11EdgeS001G021082F03LogY ^ 2))))) = N3.frac (2410864769529869739629375073636347252229972085221225289762908070097049343260860942451205642315799536030096166611464683979984120014608229726774620464729268154886487) (28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196752445997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2410864769529869739629375073636347252229972085221225289762908070097049343260860942451205642315799536030096166611464683979984120014608229726774620464729268154886487 : Int) * 1196752445997 + (1 : Int) * 28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640) * (28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640 : Int) = (2410864769553640985750404502781126754155449394880199576781211166587596340623328289901690264918609219088825918035118510067364606994448532838833800313753982066059607 : Int) * 28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640 * 1196752445997 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogP6) / ((1 : Rat) - (q11EdgeS001G021082F03LogY ^ 2))))) + ((q11EdgeS001G021082F03LogUp - q11EdgeS001G021082F03LogDown) / q11EdgeS001G021082F03LogDown)) = N3.frac (2410864769553640985750404502781126754155449394880199576781211166587596340623328289901690264918609219088825918035118510067364606994448532838833800313753982066059607) (28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G021082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (542608202738545754025182128382536726877221525407473652522682679787000764168013266428907791237090351487226664982991143179567222171758931574593726121894530252800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2410864769553640985750404502781126754155449394880199576781211166587596340623328289901690264918609219088825918035118510067364606994448532838833800313753982066059607 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640) * (542608202738545754025182128382536726877221525407473652522682679787000764168013266428907791237090351487226664982991143179567222171758931574593726121894530252800000000000000000000 : Int) = (1926520325605650523494067580566154356296364791916730176554083684483780849301410327948107134692661170269297677494113836057856274222380565914069990528976042027925709508535099351227 : Int) * 28448296939738667628635468772542341546100471911283354633381225682016705664411933942947920805211162620053509373060246047532893977798714671738059548099583947718000640 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogP6) / ((1 : Rat) - (q11EdgeS001G021082F03LogY ^ 2))))) + ((q11EdgeS001G021082F03LogUp - q11EdgeS001G021082F03LogDown) / q11EdgeS001G021082F03LogDown)) + ((q11EdgeS001G021082F03LogK : Rat) * L2.hi)) = N3.frac (1926520325605650523494067580566154356296364791916730176554083684483780849301410327948107134692661170269297677494113836057856274222380565914069990528976042027925709508535099351227) (542608202738545754025182128382536726877221525407473652522682679787000764168013266428907791237090351487226664982991143179567222171758931574593726121894530252800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (542608202738545754025182128382536726877221525407473652522682679787000764168013266428907791237090351487226664982991143179567222171758931574593726121894530252800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903795571941 : Int) * 542608202738545754025182128382536726877221525407473652522682679787000764168013266428907791237090351487226664982991143179567222171758931574593726121894530252800000000000000000000 ≤ (1926520325605197119890977938466956345973842996892441503214365970948189640712691419208568410091766998598395317738196448080473445448571179157153847864089016593069212168514005606213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120513295343210994511287013932025768441396364413535570277509808078534639486940718302881548268807724679196413806783303043361264265752209574805838899699954547941119141245288972288 rfl
  have hInt114 : (1926520325605197119890977938466956345973842996892441503214365970948189640712691419208568410091766998598395317738196448080473445448571179157153847864089016593069212168514005606213 : Int) * 1099511627776 < ((3903795571941 : Int)+1) * 542608202738545754025182128382536726877221525407473652522682679787000764168013266428907791237090351487226664982991143179567222171758931574593726121894530252800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 422094907395334759513895114450510958435825160993938082245172871708466124681072548126026242968282626808030251176207840136205957906006721999787887222194575704858880858754711027711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogP6) / ((1 : Rat) - (q11EdgeS001G021082F03LogY ^ 2))))) + ((q11EdgeS001G021082F03LogK : Rat) * L2.lo))) = N3.frac (3903795571941) 1099511627776 := root129_rdn_cert (3903795571941 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (542608202738545754025182128382536726877221525407473652522682679787000764168013266428907791237090351487226664982991143179567222171758931574593726121894530252800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903795571943 : Int)-1) * 542608202738545754025182128382536726877221525407473652522682679787000764168013266428907791237090351487226664982991143179567222171758931574593726121894530252800000000000000000000 < (1926520325605650523494067580566154356296364791916730176554083684483780849301410327948107134692661170269297677494113836057856274222380565914069990528976042027925709508535099351227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76427626277261047820566879405878641957231519278619359613584994189012934039542949190100396016756723180251052018118497266442991539198925401187927799587063591548052897480312881151 rfl
  have hInt118 : (1926520325605650523494067580566154356296364791916730176554083684483780849301410327948107134692661170269297677494113836057856274222380565914069990528976042027925709508535099351227 : Int) * 1099511627776 ≤ (3903795571943 : Int) * 542608202738545754025182128382536726877221525407473652522682679787000764168013266428907791237090351487226664982991143179567222171758931574593726121894530252800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 466180576461284706204615248976658084919990006128854292909097685597987830128470317238807395220333628306975612964872645913124230632560006173405798322307466661251947102519687118848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogP6) / ((1 : Rat) - (q11EdgeS001G021082F03LogY ^ 2))))) + ((q11EdgeS001G021082F03LogUp - q11EdgeS001G021082F03LogDown) / q11EdgeS001G021082F03LogDown)) + ((q11EdgeS001G021082F03LogK : Rat) * L2.hi))) = N3.frac (3903795571943) 1099511627776 := root129_rup_cert (3903795571943 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G021082F03LogPositive.lo = N3.frac (3903795571941) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G021082F03LogPositive.hi = N3.frac (3903795571943) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903795571941 : Int) * 1099511627776 = (3903795571941 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogP6) / ((1 : Rat) - (q11EdgeS001G021082F03LogY ^ 2))))) + ((q11EdgeS001G021082F03LogK : Rat) * L2.lo))) = q11EdgeS001G021082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903795571943 : Int) * 1099511627776 = (3903795571943 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082F03LogY * q11EdgeS001G021082F03LogP6) / ((1 : Rat) - (q11EdgeS001G021082F03LogY ^ 2))))) + ((q11EdgeS001G021082F03LogUp - q11EdgeS001G021082F03LogDown) / q11EdgeS001G021082F03LogDown)) + ((q11EdgeS001G021082F03LogK : Rat) * L2.hi))) = q11EdgeS001G021082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G021082F03LogValue : QI := ⟨((3903795571941 : Rat) / 1099511627776), ((3903795571943 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G021082F03LogValue_exact : logI q11EdgeS001G021082F03LogArgument = q11EdgeS001G021082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082F03LogArgument q11EdgeS001G021082F03LogK q11EdgeS001G021082F03LogPositive q11EdgeS001G021082F03LogValue q11EdgeS001G021082F03LogK_exact q11EdgeS001G021082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F03LogArgument = N3.frac (2239070547873541549541613574207859483481) (64285540814811894020098475862025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64285540814811894020098475862025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64285540814811894020098475862024999999 rfl
  have hInt7 : (0 : Int) * 64285540814811894020098475862025000000 < (2239070547873541549541613574207859483481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2239070547873541549541613574207859483480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082F03LogPositive.lo = N3.frac (3903795571941) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G021082F03LogPositive.hi = N3.frac (3903795571943) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G021082F03LogValue.lo = N3.frac (3903795571941) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G021082F03LogValue.hi = N3.frac (3903795571943) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3903795571941 : Int) * 1099511627776 = (3903795571941 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G021082F03LogPositive.lo = q11EdgeS001G021082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3903795571943 : Int) * 1099511627776 = (3903795571943 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G021082F03LogPositive.hi = q11EdgeS001G021082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082F03AtanMagnitude : Rat := ((15770305002406046647 : Rat) / 288264742000000000)
def q11EdgeS001G021082F03AtanReduced : Rat := ((288264742000000000 : Rat) / 15770305002406046647)
def q11EdgeS001G021082F03AtanRatio : Rat := ((288264742000000000 : Rat) / 15770305002406046647)
def q11EdgeS001G021082F03AtanDown : Rat := ((20097926809 : Rat) / 1099511627776)
def q11EdgeS001G021082F03AtanUp : Rat := ((10048963405 : Rat) / 549755813888)
def q11EdgeS001G021082F03AtanIndex : Nat := 0
theorem q11EdgeS001G021082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082F03AtanArgument = q11EdgeS001G021082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082F03AtanArgument = N3.frac (15770305002406046647) (288264742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (288264742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288264741999999999 rfl
  have hInt5 : (0 : Int) * 288264742000000000 ≤ (15770305002406046647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15770305002406046647 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082F03AtanMagnitude = N3.frac (15770305002406046647) (288264742000000000) := rfl
  have hInt8 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15770305002406046647 : Int) * 288264742000000000 = (15770305002406046647 : Int) * 288264742000000000 := rfl
  have hBridge11 : q11EdgeS001G021082F03AtanArgument = q11EdgeS001G021082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082F03AtanMagnitude = q11EdgeS001G021082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G021082F03AtanMagnitude = N3.frac (15770305002406046647) (288264742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (288264742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288264741999999999 rfl
  have hInt5 : (1 : Int) * 288264742000000000 < (15770305002406046647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15482040260406046646 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15770305002406046647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15770305002406046647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 288264742000000000 * (15770305002406046647 : Int) = (288264742000000000 : Int) * 1 * (15770305002406046647 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082F03AtanMagnitude) = N3.frac (288264742000000000) (15770305002406046647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082F03AtanReduced = N3.frac (288264742000000000) (15770305002406046647) := rfl
  have hInt14 : (15770305002406046647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15770305002406046647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (288264742000000000 : Int) * 15770305002406046647 = (288264742000000000 : Int) * 15770305002406046647 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082F03AtanMagnitude) = q11EdgeS001G021082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082F03AtanIndex_exact : atIdx q11EdgeS001G021082F03AtanReduced = q11EdgeS001G021082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G021082F03AtanReduced = N3.frac (288264742000000000) (15770305002406046647) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (15770305002406046647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15770305002406046646 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (288264742000000000 : Int) * 8 < (1 : Int) * 15770305002406046647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13464187066406046646 rfl
  have hBridge13 : q11EdgeS001G021082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082F03AtanIndex]
theorem q11EdgeS001G021082F03AtanRatio_exact : (q11EdgeS001G021082F03AtanReduced - (q11EdgeS001G021082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082F03AtanReduced * ((q11EdgeS001G021082F03AtanIndex : Rat) / 4)) = q11EdgeS001G021082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G021082F03AtanReduced = N3.frac (288264742000000000) (15770305002406046647) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15770305002406046647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15770305002406046647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((288264742000000000 : Int) * 1 - (0 : Int) * 15770305002406046647) * (15770305002406046647 : Int) = (288264742000000000 : Int) * 15770305002406046647 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082F03AtanReduced - ((q11EdgeS001G021082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (288264742000000000) (15770305002406046647) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15770305002406046647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (288264742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15770305002406046647 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082F03AtanReduced * ((q11EdgeS001G021082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082F03AtanReduced * ((q11EdgeS001G021082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15770305002406046647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15770305002406046647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (288264742000000000 : Int) * 1 * (15770305002406046647 : Int) = (288264742000000000 : Int) * 15770305002406046647 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082F03AtanReduced - ((q11EdgeS001G021082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082F03AtanReduced * ((q11EdgeS001G021082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (288264742000000000) (15770305002406046647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082F03AtanRatio = N3.frac (288264742000000000) (15770305002406046647) := rfl
  have hInt35 : (15770305002406046647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15770305002406046647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (288264742000000000 : Int) * 15770305002406046647 = (288264742000000000 : Int) * 15770305002406046647 := rfl
  have hBridge38 : ((q11EdgeS001G021082F03AtanReduced - ((q11EdgeS001G021082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082F03AtanReduced * ((q11EdgeS001G021082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082F03AtanDown_exact : rdn q11EdgeS001G021082F03AtanRatio = q11EdgeS001G021082F03AtanDown := by
  have hBridge1 : q11EdgeS001G021082F03AtanRatio = N3.frac (288264742000000000) (15770305002406046647) := rfl
  have hInt2 : 0 < (15770305002406046647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20097926809 : Int) * 15770305002406046647 ≤ (288264742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12885379381554140577 rfl
  have hInt4 : (288264742000000000 : Int) * 1099511627776 < ((20097926809 : Int)+1) * 15770305002406046647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2884925620851906069 rfl
  have hBridge5 : (rdn q11EdgeS001G021082F03AtanRatio) = N3.frac (20097926809) 1099511627776 := root129_rdn_cert (20097926809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20097926809 : Int) * 1099511627776 = (20097926809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082F03AtanRatio) = q11EdgeS001G021082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082F03AtanUp_exact : rup q11EdgeS001G021082F03AtanRatio = q11EdgeS001G021082F03AtanUp := by
  have hBridge1 : q11EdgeS001G021082F03AtanRatio = N3.frac (288264742000000000) (15770305002406046647) := rfl
  have hInt2 : 0 < (15770305002406046647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20097926810 : Int)-1) * 15770305002406046647 < (288264742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12885379381554140576 rfl
  have hInt4 : (288264742000000000 : Int) * 1099511627776 ≤ (20097926810 : Int) * 15770305002406046647 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2884925620851906070 rfl
  have hBridge5 : (rup q11EdgeS001G021082F03AtanRatio) = N3.frac (20097926810) 1099511627776 := root129_rup_cert (20097926810 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082F03AtanUp = N3.frac (10048963405) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20097926810 : Int) * 549755813888 = (10048963405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082F03AtanRatio) = q11EdgeS001G021082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082F03AtanH0 : Rat := ((8946499513955541774100252008707926855170144969673342040870748137510366711013129815155510611182908045568271989716565767614133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G021082F03AtanH1 : Rat := ((2466570566583081105097005145871049554013959109561847605080962818347816597439101698311136502099009147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G021082F03AtanH2 : Rat := ((1224132873768194616378516730512184876328661260144942784263108402628049713493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G021082F03AtanH3 : Rat := ((144651071937071640373260485274705129330230335477855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G021082F03AtanH4 : Rat := ((13294548675802741633465607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G021082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082F03AtanP1 : Rat := ((403926662019920922481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G021082F03AtanP2 : Rat := ((163156748290555427443819019996494011195361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G021082F03AtanP3 : Rat := ((65903360723028492868313193213837216325076344703785532627810641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G021082F03AtanP4 : Rat := ((26620124512747661395389384423410247464802421254326142517494587089938254004107920321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G021082F03AtanP5 : Rat := ((10752578036988836752598910299354484132960668928185167616216403037289820581743209876115820238272765636401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G021082F03AtanP6 : Rat := ((4343252954589614634285955429666564197917280360201406455869070828595777277588936374564201602027779737364124337038224952830881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G021082F03AtanH6_exact : hsum (-q11EdgeS001G021082F03AtanDown ^ 2) 6 0 = q11EdgeS001G021082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge8 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (-403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082F03AtanH5_exact : hsum (-q11EdgeS001G021082F03AtanDown ^ 2) 5 1 = q11EdgeS001G021082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge8 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (-403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-403926662019920922481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH6)) = q11EdgeS001G021082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F03AtanDown ^ 2) 5 0 q11EdgeS001G021082F03AtanH6 q11EdgeS001G021082F03AtanH5 q11EdgeS001G021082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2831e7cc3c134688 : q11EdgeS001G021082F03AtanH4 = N3.frac (13294548675802741633465607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanH4_exact : hsum (-q11EdgeS001G021082F03AtanDown ^ 2) 4 2 = q11EdgeS001G021082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge8 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (-403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F03AtanH4 = N3.frac (13294548675802741633465607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2831e7cc3c134688
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-403926662019920922481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-403926662019920922481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH5) = N3.frac (-403926662019920922481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-403926662019920922481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294548675802741633465607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH5)) = N3.frac (13294548675802741633465607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294548675802741633465607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294548675802741633465607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH5)) = q11EdgeS001G021082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F03AtanDown ^ 2) 4 1 q11EdgeS001G021082F03AtanH5 q11EdgeS001G021082F03AtanH4 q11EdgeS001G021082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_03d0aa1ff29fb5e1 : q11EdgeS001G021082F03AtanH3 = N3.frac (144651071937071640373260485274705129330230335477855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanH3_exact : hsum (-q11EdgeS001G021082F03AtanDown ^ 2) 3 3 = q11EdgeS001G021082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge8 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (-403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F03AtanH3 = N3.frac (144651071937071640373260485274705129330230335477855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03d0aa1ff29fb5e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F03AtanH4 = N3.frac (13294548675802741633465607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2831e7cc3c134688
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-403926662019920922481 : Int) * (13294548675802741633465607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5370022669678361272044737743841373672426610967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH4) = N3.frac (-5370022669678361272044737743841373672426610967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5370022669678361272044737743841373672426610967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144651071937071640373260485274705129330230335477855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH4)) = N3.frac (144651071937071640373260485274705129330230335477855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144651071937071640373260485274705129330230335477855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144651071937071640373260485274705129330230335477855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH4)) = q11EdgeS001G021082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F03AtanDown ^ 2) 3 2 q11EdgeS001G021082F03AtanH4 q11EdgeS001G021082F03AtanH3 q11EdgeS001G021082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a29d66384feb3398 : q11EdgeS001G021082F03AtanH2 = N3.frac (1224132873768194616378516730512184876328661260144942784263108402628049713493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanH2_exact : hsum (-q11EdgeS001G021082F03AtanDown ^ 2) 2 4 = q11EdgeS001G021082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge8 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (-403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F03AtanH2 = N3.frac (1224132873768194616378516730512184876328661260144942784263108402628049713493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a29d66384feb3398
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F03AtanH3 = N3.frac (144651071937071640373260485274705129330230335477855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03d0aa1ff29fb5e1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-403926662019920922481 : Int) * (144651071937071640373260485274705129330230335477855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-58428424645144804541687500531531027957016077972230743032938973547158255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH3) = N3.frac (-58428424645144804541687500531531027957016077972230743032938973547158255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-58428424645144804541687500531531027957016077972230743032938973547158255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224132873768194616378516730512184876328661260144942784263108402628049713493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH3)) = N3.frac (1224132873768194616378516730512184876328661260144942784263108402628049713493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224132873768194616378516730512184876328661260144942784263108402628049713493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224132873768194616378516730512184876328661260144942784263108402628049713493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH3)) = q11EdgeS001G021082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F03AtanDown ^ 2) 2 3 q11EdgeS001G021082F03AtanH3 q11EdgeS001G021082F03AtanH2 q11EdgeS001G021082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_212c945a931b49ec : q11EdgeS001G021082F03AtanH1 = N3.frac (2466570566583081105097005145871049554013959109561847605080962818347816597439101698311136502099009147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanH1_exact : hsum (-q11EdgeS001G021082F03AtanDown ^ 2) 1 5 = q11EdgeS001G021082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge8 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (-403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F03AtanH1 = N3.frac (2466570566583081105097005145871049554013959109561847605080962818347816597439101698311136502099009147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_212c945a931b49ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F03AtanH2 = N3.frac (1224132873768194616378516730512184876328661260144942784263108402628049713493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a29d66384feb3398
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-403926662019920922481 : Int) * (1224132873768194616378516730512184876328661260144942784263108402628049713493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-494459905570040069244924754783138352164613760086344207870238686847185837538136965384708312736133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH2) = N3.frac (-494459905570040069244924754783138352164613760086344207870238686847185837538136965384708312736133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-494459905570040069244924754783138352164613760086344207870238686847185837538136965384708312736133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466570566583081105097005145871049554013959109561847605080962818347816597439101698311136502099009147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH2)) = N3.frac (2466570566583081105097005145871049554013959109561847605080962818347816597439101698311136502099009147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466570566583081105097005145871049554013959109561847605080962818347816597439101698311136502099009147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466570566583081105097005145871049554013959109561847605080962818347816597439101698311136502099009147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH2)) = q11EdgeS001G021082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F03AtanDown ^ 2) 1 4 q11EdgeS001G021082F03AtanH2 q11EdgeS001G021082F03AtanH1 q11EdgeS001G021082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0bdf983e75476512 : q11EdgeS001G021082F03AtanH0 = N3.frac (8946499513955541774100252008707926855170144969673342040870748137510366711013129815155510611182908045568271989716565767614133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanH0_exact : hsum (-q11EdgeS001G021082F03AtanDown ^ 2) 0 6 = q11EdgeS001G021082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge8 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (-403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082F03AtanH0 = N3.frac (8946499513955541774100252008707926855170144969673342040870748137510366711013129815155510611182908045568271989716565767614133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0bdf983e75476512
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082F03AtanH1 = N3.frac (2466570566583081105097005145871049554013959109561847605080962818347816597439101698311136502099009147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_212c945a931b49ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-403926662019920922481 : Int) * (2466570566583081105097005145871049554013959109561847605080962818347816597439101698311136502099009147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-996313615596489057507922282509289382285602479917431087486532902977299275224924236210537932769540357132501169004296933707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH1) = N3.frac (-996313615596489057507922282509289382285602479917431087486532902977299275224924236210537932769540357132501169004296933707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-996313615596489057507922282509289382285602479917431087486532902977299275224924236210537932769540357132501169004296933707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946499513955541774100252008707926855170144969673342040870748137510366711013129815155510611182908045568271989716565767614133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH1)) = N3.frac (8946499513955541774100252008707926855170144969673342040870748137510366711013129815155510611182908045568271989716565767614133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946499513955541774100252008707926855170144969673342040870748137510366711013129815155510611182908045568271989716565767614133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946499513955541774100252008707926855170144969673342040870748137510366711013129815155510611182908045568271989716565767614133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082F03AtanDown ^ 2)) * q11EdgeS001G021082F03AtanH1)) = q11EdgeS001G021082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082F03AtanDown ^ 2) 0 5 q11EdgeS001G021082F03AtanH1 q11EdgeS001G021082F03AtanH0 q11EdgeS001G021082F03AtanH1_exact hBridge33
theorem q11EdgeS001G021082F03AtanP0_exact : (q11EdgeS001G021082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G021082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5e20d9494fa84491 : q11EdgeS001G021082F03AtanP1 = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanP1_exact : (q11EdgeS001G021082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G021082F03AtanP1 = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e20d9494fa84491
  have hBridge2 : q11EdgeS001G021082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge10 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (403926662019920922481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F03AtanP0 * (q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (403926662019920922481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (403926662019920922481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F03AtanP0 * (q11EdgeS001G021082F03AtanDown ^ 2)) = q11EdgeS001G021082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F03AtanDown ^ 2) 0 q11EdgeS001G021082F03AtanP0 q11EdgeS001G021082F03AtanP1 q11EdgeS001G021082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_be150aeef6c76690 : q11EdgeS001G021082F03AtanP2 = N3.frac (163156748290555427443819019996494011195361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanP2_exact : (q11EdgeS001G021082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G021082F03AtanP2 = N3.frac (163156748290555427443819019996494011195361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be150aeef6c76690
  have hBridge2 : q11EdgeS001G021082F03AtanP1 = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e20d9494fa84491
  have hBridge3 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge10 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (403926662019920922481 : Int) * (403926662019920922481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (163156748290555427443819019996494011195361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F03AtanP1 * (q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (163156748290555427443819019996494011195361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163156748290555427443819019996494011195361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (163156748290555427443819019996494011195361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F03AtanP1 * (q11EdgeS001G021082F03AtanDown ^ 2)) = q11EdgeS001G021082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F03AtanDown ^ 2) 1 q11EdgeS001G021082F03AtanP1 q11EdgeS001G021082F03AtanP2 q11EdgeS001G021082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dcd5f153af207c82 : q11EdgeS001G021082F03AtanP3 = N3.frac (65903360723028492868313193213837216325076344703785532627810641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanP3_exact : (q11EdgeS001G021082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G021082F03AtanP3 = N3.frac (65903360723028492868313193213837216325076344703785532627810641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dcd5f153af207c82
  have hBridge2 : q11EdgeS001G021082F03AtanP2 = N3.frac (163156748290555427443819019996494011195361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be150aeef6c76690
  have hBridge3 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge10 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163156748290555427443819019996494011195361 : Int) * (403926662019920922481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (65903360723028492868313193213837216325076344703785532627810641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F03AtanP2 * (q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (65903360723028492868313193213837216325076344703785532627810641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65903360723028492868313193213837216325076344703785532627810641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (65903360723028492868313193213837216325076344703785532627810641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F03AtanP2 * (q11EdgeS001G021082F03AtanDown ^ 2)) = q11EdgeS001G021082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F03AtanDown ^ 2) 2 q11EdgeS001G021082F03AtanP2 q11EdgeS001G021082F03AtanP3 q11EdgeS001G021082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6f4d3a10c1b90d9b : q11EdgeS001G021082F03AtanP4 = N3.frac (26620124512747661395389384423410247464802421254326142517494587089938254004107920321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanP4_exact : (q11EdgeS001G021082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G021082F03AtanP4 = N3.frac (26620124512747661395389384423410247464802421254326142517494587089938254004107920321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f4d3a10c1b90d9b
  have hBridge2 : q11EdgeS001G021082F03AtanP3 = N3.frac (65903360723028492868313193213837216325076344703785532627810641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dcd5f153af207c82
  have hBridge3 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge10 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65903360723028492868313193213837216325076344703785532627810641 : Int) * (403926662019920922481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (26620124512747661395389384423410247464802421254326142517494587089938254004107920321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F03AtanP3 * (q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (26620124512747661395389384423410247464802421254326142517494587089938254004107920321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26620124512747661395389384423410247464802421254326142517494587089938254004107920321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (26620124512747661395389384423410247464802421254326142517494587089938254004107920321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F03AtanP3 * (q11EdgeS001G021082F03AtanDown ^ 2)) = q11EdgeS001G021082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F03AtanDown ^ 2) 3 q11EdgeS001G021082F03AtanP3 q11EdgeS001G021082F03AtanP4 q11EdgeS001G021082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5051f06ef20b3e98 : q11EdgeS001G021082F03AtanP5 = N3.frac (10752578036988836752598910299354484132960668928185167616216403037289820581743209876115820238272765636401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanP5_exact : (q11EdgeS001G021082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G021082F03AtanP5 = N3.frac (10752578036988836752598910299354484132960668928185167616216403037289820581743209876115820238272765636401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5051f06ef20b3e98
  have hBridge2 : q11EdgeS001G021082F03AtanP4 = N3.frac (26620124512747661395389384423410247464802421254326142517494587089938254004107920321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f4d3a10c1b90d9b
  have hBridge3 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge10 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26620124512747661395389384423410247464802421254326142517494587089938254004107920321 : Int) * (403926662019920922481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10752578036988836752598910299354484132960668928185167616216403037289820581743209876115820238272765636401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F03AtanP4 * (q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (10752578036988836752598910299354484132960668928185167616216403037289820581743209876115820238272765636401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10752578036988836752598910299354484132960668928185167616216403037289820581743209876115820238272765636401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10752578036988836752598910299354484132960668928185167616216403037289820581743209876115820238272765636401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F03AtanP4 * (q11EdgeS001G021082F03AtanDown ^ 2)) = q11EdgeS001G021082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F03AtanDown ^ 2) 4 q11EdgeS001G021082F03AtanP4 q11EdgeS001G021082F03AtanP5 q11EdgeS001G021082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e566602274156fbf : q11EdgeS001G021082F03AtanP6 = N3.frac (4343252954589614634285955429666564197917280360201406455869070828595777277588936374564201602027779737364124337038224952830881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanP6_exact : (q11EdgeS001G021082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G021082F03AtanP6 = N3.frac (4343252954589614634285955429666564197917280360201406455869070828595777277588936374564201602027779737364124337038224952830881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e566602274156fbf
  have hBridge2 : q11EdgeS001G021082F03AtanP5 = N3.frac (10752578036988836752598910299354484132960668928185167616216403037289820581743209876115820238272765636401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5051f06ef20b3e98
  have hBridge3 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20097926809 : Int) * (20097926809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (403926662019920922481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082F03AtanDown ^ 2) = (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanDown) := pow_two q11EdgeS001G021082F03AtanDown
  have hBridge10 : (q11EdgeS001G021082F03AtanDown ^ 2) = N3.frac (403926662019920922481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10752578036988836752598910299354484132960668928185167616216403037289820581743209876115820238272765636401 : Int) * (403926662019920922481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4343252954589614634285955429666564197917280360201406455869070828595777277588936374564201602027779737364124337038224952830881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082F03AtanP5 * (q11EdgeS001G021082F03AtanDown ^ 2)) = N3.frac (4343252954589614634285955429666564197917280360201406455869070828595777277588936374564201602027779737364124337038224952830881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4343252954589614634285955429666564197917280360201406455869070828595777277588936374564201602027779737364124337038224952830881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4343252954589614634285955429666564197917280360201406455869070828595777277588936374564201602027779737364124337038224952830881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082F03AtanP5 * (q11EdgeS001G021082F03AtanDown ^ 2)) = q11EdgeS001G021082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082F03AtanDown ^ 2) 5 q11EdgeS001G021082F03AtanP5 q11EdgeS001G021082F03AtanP6 q11EdgeS001G021082F03AtanP5_exact hBridge19
def q11EdgeS001G021082F03AtanSeries : QI := ⟨((2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951 : Rat) / (45045 * 2 ^ 520)), ((2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G021082F03AtanShifted : QI := ⟨((2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951 : Rat) / (45045 * 2 ^ 520)), ((2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G021082F03AtanPositive : QI := ⟨((4578375994928260014070274003640731841080671403959426286133742677763832426951469197590300584827014003714407532551497190242867554810447233306824152803793597674143742216692874307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4578375994930942111776547098178417291390768214174575581465029125295988116888188326748768602627657349800461546697673550258476314153985712340260627399329492896258944028691874749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G021082F03AtanValue : QI := ⟨((1707013137295 : Rat) / 1099511627776), ((1707013137297 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cafb18f125f3a6dc : q11EdgeS001G021082F03AtanSeries.lo = N3.frac (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e0eef01ba51304f : q11EdgeS001G021082F03AtanSeries.hi = N3.frac (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanSeries_exact : atser q11EdgeS001G021082F03AtanRatio = q11EdgeS001G021082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082F03AtanRatio q11EdgeS001G021082F03AtanDown q11EdgeS001G021082F03AtanUp q11EdgeS001G021082F03AtanH0 q11EdgeS001G021082F03AtanP6 q11EdgeS001G021082F03AtanSeries
    q11EdgeS001G021082F03AtanDown_exact q11EdgeS001G021082F03AtanUp_exact q11EdgeS001G021082F03AtanH0_exact q11EdgeS001G021082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F03AtanDown = N3.frac (20097926809) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082F03AtanUp = N3.frac (10048963405) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G021082F03AtanH0 = N3.frac (8946499513955541774100252008707926855170144969673342040870748137510366711013129815155510611182908045568271989716565767614133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0bdf983e75476512
  have hBridge7 : q11EdgeS001G021082F03AtanP6 = N3.frac (4343252954589614634285955429666564197917280360201406455869070828595777277588936374564201602027779737364124337038224952830881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e566602274156fbf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (20097926809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20097926809 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20097926809 : Int) * (8946499513955541774100252008707926855170144969673342040870748137510366711013129815155510611182908045568271989716565767614133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (179806092428232552655808876699467144593335116842414352975842982696756417636691937263011151216576942811608367261928339452343747587991597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanH0) = N3.frac (179806092428232552655808876699467144593335116842414352975842982696756417636691937263011151216576942811608367261928339452343747587991597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20097926809 : Int) * (4343252954589614634285955429666564197917280360201406455869070828595777277588936374564201602027779737364124337038224952830881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (87290379994315075551394434202074754524241290915661023448916673999954915971447719244149133069074863146317413508169892937272523692988729 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanP6) = N3.frac (87290379994315075551394434202074754524241290915661023448916673999954915971447719244149133069074863146317413508169892937272523692988729) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (87290379994315075551394434202074754524241290915661023448916673999954915971447719244149133069074863146317413508169892937272523692988729 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (87290379994315075551394434202074754524241290915661023448916673999954915971447719244149133069074863146317413508169892937272523692988729 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanP6) / (13 : Rat)) = N3.frac (87290379994315075551394434202074754524241290915661023448916673999954915971447719244149133069074863146317413508169892937272523692988729) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((179806092428232552655808876699467144593335116842414352975842982696756417636691937263011151216576942811608367261928339452343747587991597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (87290379994315075551394434202074754524241290915661023448916673999954915971447719244149133069074863146317413508169892937272523692988729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanH0) - ((q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanP6) / (13 : Rat))) = N3.frac (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((179806092428232552655808876699467144593335116842414352975842982696756417636691937263011151216576942811608367261928339452343747587991597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (87290379994315075551394434202074754524241290915661023448916673999954915971447719244149133069074863146317413508169892937272523692988729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2825838959586562499296789967184094926866031342864423749852280680295793779264264064259728258016699808370511756498417771325386879324739057074696764731325821985921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanH0) + ((q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanP6) / (13 : Rat))) = N3.frac (2825838959586562499296789967184094926866031342864423749852280680295793779264264064259728258016699808370511756498417771325386879324739057074696764731325821985921) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10048963405 : Int) * 1099511627776 - (20097926809 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G021082F03AtanUp - q11EdgeS001G021082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2825838959586562499296789967184094926866031342864423749852280680295793779264264064259728258016699808370511756498417771325386879324739057074696764731325821985921 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanH0) + ((q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G021082F03AtanUp - q11EdgeS001G021082F03AtanDown)) = N3.frac (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082F03AtanSeries.lo = N3.frac (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cafb18f125f3a6dc
  have hBridge52 : q11EdgeS001G021082F03AtanSeries.hi = N3.frac (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e0eef01ba51304f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanH0) - ((q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanP6) / (13 : Rat))) = q11EdgeS001G021082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanH0) + ((q11EdgeS001G021082F03AtanDown * q11EdgeS001G021082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G021082F03AtanUp - q11EdgeS001G021082F03AtanDown)) = q11EdgeS001G021082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_60a7bb8ed5457eff : q11EdgeS001G021082F03AtanShifted.lo = N3.frac (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_538ec18213367efb : q11EdgeS001G021082F03AtanShifted.hi = N3.frac (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanShifted_exact : atanS q11EdgeS001G021082F03AtanReduced = q11EdgeS001G021082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082F03AtanReduced q11EdgeS001G021082F03AtanRatio q11EdgeS001G021082F03AtanIndex q11EdgeS001G021082F03AtanSeries q11EdgeS001G021082F03AtanShifted
    q11EdgeS001G021082F03AtanIndex_exact q11EdgeS001G021082F03AtanRatio_exact q11EdgeS001G021082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F03AtanSeries.lo = N3.frac (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cafb18f125f3a6dc
  have hBridge5 : q11EdgeS001G021082F03AtanSeries.hi = N3.frac (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e0eef01ba51304f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082F03AtanSeries.lo) = N3.frac (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082F03AtanSeries.hi) = N3.frac (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082F03AtanShifted.lo = N3.frac (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60a7bb8ed5457eff
  have hBridge17 : q11EdgeS001G021082F03AtanShifted.hi = N3.frac (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_538ec18213367efb
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082F03AtanSeries.lo) = q11EdgeS001G021082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082F03AtanSeries.hi) = q11EdgeS001G021082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_47170ec280ea4efc : q11EdgeS001G021082F03AtanPositive.lo = N3.frac (4578375994928260014070274003640731841080671403959426286133742677763832426951469197590300584827014003714407532551497190242867554810447233306824152803793597674143742216692874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_012cdcd001aabeec : q11EdgeS001G021082F03AtanPositive.hi = N3.frac (4578375994930942111776547098178417291390768214174575581465029125295988116888188326748768602627657349800461546697673550258476314153985712340260627399329492896258944028691874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082F03AtanPositive_exact : atanP q11EdgeS001G021082F03AtanMagnitude = q11EdgeS001G021082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082F03AtanMagnitude q11EdgeS001G021082F03AtanReduced q11EdgeS001G021082F03AtanShifted q11EdgeS001G021082F03AtanPositive
    q11EdgeS001G021082F03AtanReduced_exact q11EdgeS001G021082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F03AtanMagnitude = N3.frac (15770305002406046647) (288264742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (288264742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288264741999999999 rfl
  have hInt7 : (1 : Int) * 288264742000000000 < (15770305002406046647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15482040260406046646 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082F03AtanShifted.lo = N3.frac (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60a7bb8ed5457eff
  have hBridge24 : q11EdgeS001G021082F03AtanShifted.hi = N3.frac (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_538ec18213367efb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2825838959727181662745773837246678974082064519106869353188624305786244504510588934234864600375018996783006752339312175437750640653064511139170305542947662963841 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4578375994928260014070274003640731841080671403959426286133742677763832426951469197590300584827014003714407532551497190242867554810447233306824152803793597674143742216692874307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082F03AtanShifted.hi) = N3.frac (4578375994928260014070274003640731841080671403959426286133742677763832426951469197590300584827014003714407532551497190242867554810447233306824152803793597674143742216692874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2825838959586562499296185044850734323392460179435403371803427688149748248371763071708908570449017675676149803006249082523782899649127439716641466142133410093951 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4578375994930942111776547098178417291390768214174575581465029125295988116888188326748768602627657349800461546697673550258476314153985712340260627399329492896258944028691874749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082F03AtanShifted.lo) = N3.frac (4578375994930942111776547098178417291390768214174575581465029125295988116888188326748768602627657349800461546697673550258476314153985712340260627399329492896258944028691874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082F03AtanPositive.lo = N3.frac (4578375994928260014070274003640731841080671403959426286133742677763832426951469197590300584827014003714407532551497190242867554810447233306824152803793597674143742216692874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47170ec280ea4efc
  have hBridge46 : q11EdgeS001G021082F03AtanPositive.hi = N3.frac (4578375994930942111776547098178417291390768214174575581465029125295988116888188326748768602627657349800461546697673550258476314153985712340260627399329492896258944028691874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_012cdcd001aabeec
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4578375994928260014070274003640731841080671403959426286133742677763832426951469197590300584827014003714407532551497190242867554810447233306824152803793597674143742216692874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4578375994928260014070274003640731841080671403959426286133742677763832426951469197590300584827014003714407532551497190242867554810447233306824152803793597674143742216692874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082F03AtanShifted.hi) = q11EdgeS001G021082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4578375994930942111776547098178417291390768214174575581465029125295988116888188326748768602627657349800461546697673550258476314153985712340260627399329492896258944028691874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4578375994930942111776547098178417291390768214174575581465029125295988116888188326748768602627657349800461546697673550258476314153985712340260627399329492896258944028691874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082F03AtanShifted.lo) = q11EdgeS001G021082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082F03AtanValue_exact : atanI q11EdgeS001G021082F03AtanArgument = q11EdgeS001G021082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082F03AtanArgument q11EdgeS001G021082F03AtanMagnitude q11EdgeS001G021082F03AtanPositive q11EdgeS001G021082F03AtanValue
    q11EdgeS001G021082F03AtanMagnitude_exact q11EdgeS001G021082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F03AtanArgument = N3.frac (15770305002406046647) (288264742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (288264742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288264741999999999 rfl
  have hInt7 : (0 : Int) * 288264742000000000 ≤ (15770305002406046647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15770305002406046647 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082F03AtanPositive.lo = N3.frac (4578375994928260014070274003640731841080671403959426286133742677763832426951469197590300584827014003714407532551497190242867554810447233306824152803793597674143742216692874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47170ec280ea4efc
  have hBridge10 : q11EdgeS001G021082F03AtanPositive.hi = N3.frac (4578375994930942111776547098178417291390768214174575581465029125295988116888188326748768602627657349800461546697673550258476314153985712340260627399329492896258944028691874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_012cdcd001aabeec
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707013137295 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4578375994928260014070274003640731841080671403959426286133742677763832426951469197590300584827014003714407532551497190242867554810447233306824152803793597674143742216692874307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 973286362167047602202188127499997871748785170178481326283074172097697722961010554668494232513071703241721684402101367468726466285462411683535262040665503680112748749737951232 rfl
  have hInt13 : (4578375994928260014070274003640731841080671403959426286133742677763832426951469197590300584827014003714407532551497190242867554810447233306824152803793597674143742216692874307 : Int) * 1099511627776 < ((1707013137295 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1975711236486586608492694470371986204483187649101715742562423021420109214219960751825843793663335351935512129328417500503477360136725738918208408464603334719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G021082F03AtanPositive.lo) = N3.frac (1707013137295) 1099511627776 := root129_rdn_cert (1707013137295 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707013137297 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4578375994930942111776547098178417291390768214174575581465029125295988116888188326748768602627657349800461546697673550258476314153985712340260627399329492896258944028691874749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 973286378392019493030569175554121563320958835460403363646497723162282919724394554595665121437232314585788277804170252874364909608259574710334970240663283385878453218101428223 rfl
  have hInt17 : (4578375994930942111776547098178417291390768214174575581465029125295988116888188326748768602627657349800461546697673550258476314153985712340260627399329492896258944028691874749 : Int) * 1099511627776 ≤ (1707013137297 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1975711220261614717664313422317862512911013983819793705198999470355524017456576751898672904739174740591445535926348615097838916813928575891408700264605555014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G021082F03AtanPositive.hi) = N3.frac (1707013137297) 1099511627776 := root129_rup_cert (1707013137297 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082F03AtanValue.lo = N3.frac (1707013137295) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G021082F03AtanValue.hi = N3.frac (1707013137297) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707013137295 : Int) * 1099511627776 = (1707013137295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082F03AtanPositive.lo) = q11EdgeS001G021082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707013137297 : Int) * 1099511627776 = (1707013137297 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082F03AtanPositive.hi) = q11EdgeS001G021082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082F03 : EV := ⟨⟨((2606902537967 : Rat) / 549755813888), ((5213805075941 : Rat) / 1099511627776)⟩, ⟨((3903795571941 : Rat) / 2199023255552), ((3903795571943 : Rat) / 2199023255552)⟩, ⟨((1707013137295 : Rat) / 1099511627776), ((1707013137297 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G021082F03AtU_exact : edge q11EdgeS001G021082F03U q11EdgeS001G021082Y = q11EdgeS001G021082F03 := by
  refine q11Edge082_exact q11EdgeS001G021082F03U q11EdgeS001G021082Y q11EdgeS001G021082F03LogArgument q11EdgeS001G021082F03AtanArgument q11EdgeS001G021082F03LogValue q11EdgeS001G021082F03AtanValue q11EdgeS001G021082F03
    q11EdgeS001G021082F03LogArgument_exact q11EdgeS001G021082F03AtanArgument_exact q11EdgeS001G021082F03LogValue_exact q11EdgeS001G021082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082F03U = N3.frac (47310915007218139941) (8017826439554045000) := rfl
  have hBridge5 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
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
  have hInt17 : 0 < (8017826439554045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8017826439554044999 rfl
  have hInt18 : (0 : Int) * 8017826439554045000 ≤ (47310915007218139941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47310915007218139941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082F03LogValue.lo = N3.frac (3903795571941) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G021082F03LogValue.hi = N3.frac (3903795571943) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3903795571941 : Int) * (2199023255552 : Int) = (3903795571941 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.lo) = N3.frac (3903795571941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3903795571943 : Int) * (2199023255552 : Int) = (3903795571943 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.hi) = N3.frac (3903795571943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082F03AtanValue.lo = N3.frac (1707013137295) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G021082F03AtanValue.hi = N3.frac (1707013137297) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3903795571941 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704772316389 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.lo) - (1 : Rat)) = N3.frac (1704772316389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47310915007218139941 : Int) * (1704772316389 : Int) * (17631386799559036978950307840000 : Int) = (80654338167338371082238529793049 : Int) * 8017826439554045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.lo) - (1 : Rat))) = N3.frac (80654338167338371082238529793049) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (1707013137295 : Int) * (13774520937155497639804928 : Int) = (2306586101310720716671875 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082F03AtanValue.lo) = N3.frac (2306586101310720716671875) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((80654338167338371082238529793049 : Int) * 13774520937155497639804928 + (2306586101310720716671875 : Int) * 17631386799559036978950307840000) * (17631386799559036978950307840000 : Int) = (83606768377016093599578529793049 : Int) * 17631386799559036978950307840000 * 13774520937155497639804928 := rfl
  have hBridge57 : ((q11EdgeS001G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F03AtanValue.lo)) = N3.frac (83606768377016093599578529793049) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3903795571943 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704772316391 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.hi) - (1 : Rat)) = N3.frac (1704772316391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (47310915007218139941 : Int) * (1704772316391 : Int) * (17631386799559036978950307840000 : Int) = (80654338167432992912252966072931 : Int) * 8017826439554045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.hi) - (1 : Rat))) = N3.frac (80654338167432992912252966072931) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (1707013137297 : Int) * (13774520937155497639804928 : Int) = (2306586101313423198628125 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082F03AtanValue.hi) = N3.frac (2306586101313423198628125) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17631386799559036978950307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((80654338167432992912252966072931 : Int) * 13774520937155497639804928 + (2306586101313423198628125 : Int) * 17631386799559036978950307840000) * (17631386799559036978950307840000 : Int) = (83606768377114174606496966072931 : Int) * 17631386799559036978950307840000 * 13774520937155497639804928 := rfl
  have hBridge77 : ((q11EdgeS001G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F03AtanValue.hi)) = N3.frac (83606768377114174606496966072931) (17631386799559036978950307840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17631386799559036978950307840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5213805075934 : Int) * 17631386799559036978950307840000 ≤ (83606768377016093599578529793049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7336705669440712952342877569024 rfl
  have hInt80 : (83606768377016093599578529793049 : Int) * 1099511627776 < ((5213805075934 : Int)+1) * 17631386799559036978950307840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10294681130118324026607430270975 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F03AtanValue.lo))) = N3.frac (5213805075934) 1099511627776 := root129_rdn_cert (5213805075934 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17631386799559036978950307840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5213805075941 : Int)-1) * 17631386799559036978950307840000 < (83606768377114174606496966072931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9389592442885482836232771731455 rfl
  have hInt84 : (83606768377114174606496966072931 : Int) * 1099511627776 ≤ (5213805075941 : Int) * 17631386799559036978950307840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8241794356673554142717536108544 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F03AtanValue.hi))) = N3.frac (5213805075941) 1099511627776 := root129_rup_cert (5213805075941 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082F03.g.lo = N3.frac (2606902537967) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5213805075934 : Int) * 549755813888 = (2606902537967 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F03AtanValue.lo))) = q11EdgeS001G021082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082F03.g.hi = N3.frac (5213805075941) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5213805075941 : Int) * 1099511627776 = (5213805075941 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082F03AtanValue.hi))) = q11EdgeS001G021082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082F03.l.lo = N3.frac (3903795571941) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3903795571941 : Int) * 2199023255552 = (3903795571941 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.lo) = q11EdgeS001G021082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082F03.l.hi = N3.frac (3903795571943) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3903795571943 : Int) * 2199023255552 = (3903795571943 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082F03LogValue.hi) = q11EdgeS001G021082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082F03.a.lo = N3.frac (1707013137295) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1707013137295 : Int) * 1099511627776 = (1707013137295 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G021082F03AtanValue.lo = q11EdgeS001G021082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082F03.a.hi = N3.frac (1707013137297) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1707013137297 : Int) * 1099511627776 = (1707013137297 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G021082F03AtanValue.hi = q11EdgeS001G021082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082F03_exact : edge (q11EdgeS001G021082X + frequencyEdge 3) q11EdgeS001G021082Y = q11EdgeS001G021082F03 := by
  rw [q11EdgeS001G021082F03U_exact]
  exact q11EdgeS001G021082F03AtU_exact

end Li2Lean.P0.Q11Data
end
